import Langlands.Endoscopy.Weighted.FacetSplitFlat
import Langlands.Endoscopy.Weighted.FacetSplitApartment
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.GroupScheme.Reductive.TitsIndexCentralizerConjugacy
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Rational.NormalizerGaloisAction

/-! # The fixed apartment of an inherited chart: proof of `SplitApartmentStatement`

Let `a : T ⟶ C.G` be the special maximal split torus of a tame chart `C`, as in `Chart.Special`.
A rational point `n` normalizing `a` through `σ : T ≅ T` acts on the characters of the chart
torus through the Weyl group of the roots `R`: some `b ∈ leviWeyl D R` satisfies
`restrict (b χ) = σ⁻¹ ≫ restrict χ` (`Chart.exists_leviWeyl_restrict`). Over the separable
closure the chart torus and its conjugate by `n` are maximal tori containing the special
torus, so a point centralizing the special torus carries one to the other
(`exists_centralizing_conj_of_isMaximalSplitTorus`); the product normalizes the chart torus
and so acts through the Weyl group of the split pinning
(`StarActionIndependence.exists_weyl_of_isNormalizingPoint`), which is `leviWeyl D R` in the
Levi coordinates of the chart (`LeviCoordinates.weyl_image`). Hence the normalizer acts on the
fixed apartment through `leviWeyl D R` (`Chart.exists_leviWeyl_direction`), isometrically for a
Weyl-invariant metric (`Chart.flatEquiv_normalizerAction`). With `Chart.flatEquiv` of the
module `FacetSplitFlat` and `Chart.Realizes.exists_inApartment` this assembles
`SplitApartmentStatement` (`splitApartmentStatement`). -/

noncomputable section

universe i x y r u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Chart

open Langlands.GroupScheme GeometricLie

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- A homomorphism into a group scheme whose underlying morphism of schemes is a monomorphism
is cancellable on the right among homomorphisms of commutative group schemes. -/
theorem groupHom_cancel {S : Scheme.{u}} {T U : CommGroupScheme S} {G : GroupScheme S}
    (j : U.toGrp ⟶ G) [Mono j.hom.hom.left] {f g : T ⟶ U}
    (h : CommGroupScheme.groupHom f ≫ j = CommGroupScheme.groupHom g ≫ j) : f = g := by
  have h' := congrArg (fun q => q.hom.hom.left) h
  simp only [Grp.comp_hom_hom, Over.comp_left] at h'
  have h'' := (cancel_mono _).1 h'
  change Additive.ofMul (CommGroupScheme.groupHom f) = Additive.ofMul (CommGroupScheme.groupHom g)
  congr 1
  apply Grp.hom_ext
  exact Over.OverMorphism.ext h''

/-- A point normalizing the chart torus normalizes the torus of the split pinning. -/
theorem isNormalizingPoint_inclusion
    {m : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj C.G).X}
    {φ : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (hm : IsNormalizingPoint C.torusIncl m φ) :
    IsNormalizingPoint C.p.toSplitPinning.inclusion
      ((sectionOver K C.g)⁻¹ * (m * sectionOver K C.g)) φ := by
  unfold IsNormalizingPoint at hm ⊢
  unfold torusIncl at hm
  rw [innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom]
  simp only [← Category.assoc]
  rw [hm]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

section SpecialTorus

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

/-- **A rational normalizing automorphism of the special torus comes from the Levi Weyl
group.** If a rational point normalizes `a` through `σ`, some element `b` of the Weyl group of
the roots `R` satisfies `restrict (b χ) = σ⁻¹ ≫ restrict χ`. Over the separable closure, the
chart torus and its conjugate by the point are maximal tori containing the special torus, so a
point centralizing the special torus carries one to the other; the product normalizes the
chart torus, and acts on its characters through the Weyl group of the split pinning. -/
theorem exists_leviWeyl_restrict {n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ C.G.X}
    {σ : T ≅ T} (hn : IsNormalizingPoint a n σ) :
    ∃ b ∈ leviWeyl D R, ∀ χ, C.restrict ha hs (b χ) = σ.inv ≫ C.restrict ha hs χ := by
  have hcomp : ∀ {X Y Z : CommGroupScheme (Spec (CommRingCat.of K))} (p : X ⟶ Y) (q : Y ⟶ Z),
      CommGroupScheme.groupHom (p ≫ q) =
        CommGroupScheme.groupHom p ≫ CommGroupScheme.groupHom q := fun _ _ => rfl
  have hnK : (BC).map a ≫ (((BC).obj C.G).innerIso
      (Langlands.GroupScheme.baseChangeBasePoint (algebraBaseMap F K) C.G n)).hom =
      CommGroupScheme.groupHom ((torBC).mapIso σ).hom ≫ (BC).map a :=
    hn.baseChangeBasePoint (algebraBaseMap F K)
  generalize Langlands.GroupScheme.baseChangeBasePoint (algebraBaseMap F K) C.G n = nK at hnK
  have hf : CommGroupScheme.groupHom (C.torusFactor ha hs) ≫ C.torusIncl = (BC).map a :=
    C.torusFactorHom_comp ha hs
  have hf₁ : CommGroupScheme.groupHom (((torBC).mapIso σ).inv ≫ C.torusFactor ha hs) ≫
      (C.torusIncl ≫ (((BC).obj C.G).innerIso nK).hom) = (BC).map a := by
    rw [hcomp, Category.assoc, ← Category.assoc _ C.torusIncl, hf, hnK, ← Category.assoc,
      ← hcomp, Iso.inv_hom_id]
    exact Category.id_comp _
  obtain ⟨z, φ, h₁, h₂⟩ := exists_centralizing_conj_of_isMaximalSplitTorus
    (H := (BC).obj C.G) (A := (torBC).obj T) C.p.toSplitPinning.isConnectedReductive
    (ha.1.1.baseChange _) ((BC).map a)
    (C.isMaximalSplitTorus_torusIncl.comp_iso _) C.isMaximalSplitTorus_torusIncl
    (((torBC).mapIso σ).inv ≫ C.torusFactor ha hs) (C.torusFactor ha hs) hf₁ hf
  have hm : C.torusIncl ≫ (((BC).obj C.G).innerIso (z * nK)).hom =
      CommGroupScheme.groupHom φ.hom ≫ C.torusIncl := by
    rw [innerIso_mul_hom, ← Category.assoc, h₁]
  have := C.isMaximalSplitTorus_torusIncl.isSplitSubtorus.mono
  have e₁ : CommGroupScheme.groupHom (C.torusFactor ha hs) ≫ CommGroupScheme.groupHom φ.hom ≫
      C.torusIncl = CommGroupScheme.groupHom ((torBC).mapIso σ).hom ≫ (BC).map a := by
    rw [← hm, innerIso_mul_hom, ← Category.assoc, hf, ← Category.assoc, hnK, Category.assoc, h₂]
  have key : C.torusFactor ha hs ≫ φ.hom = ((torBC).mapIso σ).hom ≫ C.torusFactor ha hs := by
    apply groupHom_cancel C.torusIncl
    rw [hcomp, hcomp, Category.assoc, Category.assoc, e₁, hf]
  have key' : C.torusFactor ha hs ≫ φ.inv = ((torBC).mapIso σ).inv ≫ C.torusFactor ha hs := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  obtain ⟨w, hw, hwχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint
    C.p.toSplitPinning
    (C.isNormalizingPoint_inclusion hm)
  have hmem : RootPairing.Equiv.weightHom C.p.toSplitPinning.rootDatum w ∈
      (leviWeyl D R).map C.L.conjugate := by
    rw [C.L.weyl_image]
    exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨b, hb, hbw⟩ := Subgroup.mem_map.1 hmem
  refine ⟨b, hb, fun χ => ?_⟩
  apply characterLattice.baseChange_injective (algebraBaseMap F K) T
  rw [characterLattice.baseChange_precomp, baseChange_restrict, baseChange_restrict]
  have hL : C.L.weight (b χ) = φ.inv ≫ C.L.weight χ := by
    rw [← C.L.conjugate_apply, hbw, ← hwχ]
    rfl
  rw [hL, ← Category.assoc, key']
  rfl

/-- The real cocharacter of `D` of the image of a real cocharacter of the special torus under a
rational normalizing point is its image under an element of the Weyl group of the roots `R`. -/
theorem exists_leviWeyl_direction [Mono a.hom.hom.left] (n : normalizerPoints a) :
    ∃ b ∈ leviWeyl D R, ∀ v, C.direction ha hs (RealTorusSpace.normalizerAction a n v) =
      LinearEquiv.congrLeft ℝ ℝ (b.baseChange ℤ ℚ _ _) (C.direction ha hs v) := by
  obtain ⟨b, hb, hbχ⟩ := C.exists_leviWeyl_restrict ha hs (isNormalizingPoint_normalizingAut a n)
  refine ⟨b, hb, fun v => realCocharacters_ext fun χ => ?_⟩
  have hχ : ratMap D.X χ = (b.baseChange ℤ ℚ _ _) (ratMap D.X (b.symm χ)) := by
    simp [ratMap]
  rw [direction_ratMap, hχ]
  change _ = C.direction ha hs v ((b.baseChange ℤ ℚ _ _).symm
    ((b.baseChange ℤ ℚ _ _) (ratMap D.X (b.symm χ))))
  rw [LinearEquiv.symm_apply_apply, direction_ratMap]
  have h := hbχ (b.symm χ)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]
  exact RealTorusSpace.eval_aut (normalizingAut a n) _ v

section Embedding

variable {t : Transport R k} (ht : C.Realizes t) {V : Type v} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- **The rational normalizer of the special torus acts isometrically on the fixed apartment**,
for a metric invariant under the Weyl group of the roots `R`. -/
theorem flatEquiv_normalizerAction (he : t.Invariant e) [Mono a.hom.hom.left]
    (hex : ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) →
      ∃ ψ : (GmF).toGrp ⟶ C.G, C.InApartment ψ w)
    (n : normalizerPoints a) (v : RealTorusSpace.V T) :
    ‖C.flatEquiv ha hs ht e hex (RealTorusSpace.normalizerAction a n v)‖ =
      ‖C.flatEquiv ha hs ht e hex v‖ := by
  obtain ⟨b, hb, hdir⟩ := C.exists_leviWeyl_direction ha hs n
  change ‖e.symm (C.direction ha hs (RealTorusSpace.normalizerAction a n v))‖ =
    ‖e.symm (C.direction ha hs v)‖
  rw [hdir]
  have h := he.weyl b hb (e.symm (C.direction ha hs v))
  rwa [LinearEquiv.apply_symm_apply] at h

end Embedding

end SpecialTorus

end Chart

/-- **The fixed apartment of an inherited chart** is the real cocharacter space of the special
maximal split torus of its base point. -/
theorem splitApartmentStatement : SplitApartmentStatement.{i,x,y,r,u,v} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ he Y
  obtain ⟨T, hT, a, ha, hs, -⟩ := Y.base.special
  have := ha.isSplitSubtorus.mono
  have hex := fun w hw => Y.realizes.exists_inApartment w hw
  exact ⟨{ torus := T
           incl := a
           maximal := ha
           restrict := Y.C.restrict ha hs
           emb := Y.C.flatEquiv ha hs Y.realizes e hex
           pairing := Y.C.flatEquiv_pairing ha hs Y.realizes e hex
           roots := Y.C.mem_relativeRoots_iff ha hs
           isometry := fun n v => Y.C.flatEquiv_normalizerAction ha hs Y.realizes e he hex n v
           apartment := Y.C.inApartment_restrict ha hs }⟩

end Langlands.Endoscopy.Weighted.Facet
