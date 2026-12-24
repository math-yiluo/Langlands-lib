import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Geometry.Building.RealTorusDuality
import Langlands.GroupScheme.Rational.SplitCentralEmbedding
import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.Endoscopy.Weighted.FacetApartmentSigns
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup

/-! # The fixed apartment as the real cocharacters of the special torus

An integral pairing `w : D.X →ₗ[ℤ] ℤ` gives the real cocharacter `realDirection w`; a family of
characters `φ : D.X →ₗ[ℤ] characterLattice T` of a torus turns the real cocharacters of `T` into
real cocharacters of `D` (`latticeDirection`), injectively when `T` is split and `φ` is
surjective. A real cocharacter whose values on the characters are invariant under a finite group
of automorphisms of `D.X` is a real combination of the real cocharacters of invariant integral
pairings (`mem_span_realDirection_of_invariant`), by averaging over the group.

For a tame chart `C` and a maximal split torus `a : T ⟶ C.G` whose geometric points lie in the
embedded chart torus, as in `Chart.Special`, the restricted characters give `Chart.direction`.
It is injective (`Chart.direction_injective`), since after base change `T` is a closed subtorus
of the chart torus, and it lands in the fixed apartment `t.flat e ∅` of a realized transport
(`Chart.direction_mem_flat`). A cocharacter over `F` in the chart apartment commutes with `a`,
because after base change both factor through the chart torus; by maximality it factors through
`a`, so its apartment weights are those of a cocharacter of `T`
(`Chart.InApartment.exists_cocharacter`). Hence, when every integral pairing invariant under the
transport weights is the weight of a cocharacter in the chart apartment, the real cocharacters
of `T` are linearly isomorphic to the fixed apartment (`Chart.flatEquiv`), compatibly with the
evaluation of the restricted characters (`Chart.flatEquiv_pairing`). The transport weights form
a finite group by `weightImageStatement`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r v

set_option backward.isDefEq.respectTransparency false

section LatticeDirection

variable {D : BasedDatum.{i,x,y}}

/-- The real cocharacter of an integral pairing, as an additive map. -/
def realDirectionHom : (D.X →ₗ[ℤ] ℤ) →+ RealCocharacters D where
  toFun := realDirection
  map_zero' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q χ
    simp [realDirection]
  map_add' w w' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q χ
    simp [realDirection]

variable {k' : Type u} [Field k'] (T : CommGroupScheme (Spec (CommRingCat.of k')))

/-- The integral pairing of a cocharacter with a family of characters indexed by `D.X`. -/
def latticeCopairing (φ : D.X →ₗ[ℤ] characterLattice T) :
    cocharacterLattice T →ₗ[ℤ] (D.X →ₗ[ℤ] ℤ) :=
  ((latticePairing T).comp φ).flip

@[simp]
theorem latticeCopairing_apply (φ : D.X →ₗ[ℤ] characterLattice T) (ν : cocharacterLattice T)
    (χ : D.X) : latticeCopairing T φ ν χ = latticePairing T (φ χ) ν := rfl

/-- The real cocharacter of `D` attached to a real cocharacter of a torus through a family of
characters of the torus indexed by `D.X`. -/
def latticeDirection (φ : D.X →ₗ[ℤ] characterLattice T) :
    RealTorusSpace.V T →ₗ[ℝ] RealCocharacters D :=
  LinearMap.liftBaseChange ℝ ((realDirectionHom (D := D)).toIntLinearMap ∘ₗ latticeCopairing T φ)

theorem latticeDirection_tmul (φ : D.X →ₗ[ℤ] characterLattice T) (s : ℝ)
    (ν : cocharacterLattice T) :
    latticeDirection T φ (s ⊗ₜ[ℤ] ν) = s • realDirection (latticeCopairing T φ ν) := by
  simp [latticeDirection, realDirectionHom]

theorem latticeDirection_ratMap (φ : D.X →ₗ[ℤ] characterLattice T)
    (v : RealTorusSpace.V T) (χ : D.X) :
    latticeDirection T φ v (ratMap D.X χ) = RealTorusSpace.eval T (φ χ) v := by
  induction v using TensorProduct.inductionOn with
  | tmul s ν =>
    rw [latticeDirection_tmul, LinearMap.smul_apply, realDirection_ratMap,
      RealTorusSpace.eval_tmul, latticeCopairing_apply, smul_eq_mul]
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']

/-- For a split torus and a surjective family of characters, the real direction map is
injective. -/
theorem latticeDirection_injective (hT : IsSplitTorus T.toGrp) (φ : D.X →ₗ[ℤ] characterLattice T)
    (hφ : Function.Surjective φ) : Function.Injective (latticeDirection T φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply BruhatTits.Cartan.eq_zero_of_eval_eq_zero hT
  intro ψ
  obtain ⟨χ, rfl⟩ := hφ ψ
  rw [← latticeDirection_ratMap, hv, LinearMap.zero_apply]

/-- A real cocharacter is determined by its values on the rationalized characters. -/
theorem realCocharacters_ext {z z' : RealCocharacters D}
    (h : ∀ χ, z (ratMap D.X χ) = z' (ratMap D.X χ)) : z = z' := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro q χ
  have hq : q ⊗ₜ[ℤ] χ = q • ratMap D.X χ := by
    simp [ratMap, TensorProduct.smul_tmul']
  rw [hq, map_smul, map_smul, h]

/-- **Averaging over a finite group.** A real cocharacter whose values on the rationalized
characters are invariant under a finite group of automorphisms of the characters is a real
combination of the real cocharacters of invariant integral pairings. -/
theorem mem_span_realDirection_of_invariant (H : Subgroup (D.X ≃ₗ[ℤ] D.X)) [Finite H]
    {z : RealCocharacters D}
    (hz : ∀ h ∈ H, ∀ χ, z (ratMap D.X (h χ)) = z (ratMap D.X χ)) :
    z ∈ Submodule.span ℝ
      (realDirection '' {w : D.X →ₗ[ℤ] ℤ | ∀ h ∈ H, ∀ χ, w (h χ) = w χ}) := by
  classical
  have := Fintype.ofFinite H
  let b := Module.Free.chooseBasis ℤ D.X
  let w : Module.Free.ChooseBasisIndex ℤ D.X → (D.X →ₗ[ℤ] ℤ) := fun i =>
    ∑ h : H, b.coord i ∘ₗ (h : D.X ≃ₗ[ℤ] D.X).toLinearMap
  have hw : ∀ i, ∀ g ∈ H, ∀ χ, w i (g χ) = w i χ := by
    intro i g hg χ
    simp only [w, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : H)) _ _ (fun h => by
      simp [Equiv.coe_mulRight])
  have hrepr : ∀ y : D.X,
      ∑ i, ((b.coord i y : ℤ) : ℝ) * z (ratMap D.X (b i)) = z (ratMap D.X y) := by
    intro y
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply]
  have key : (Fintype.card H : ℝ) • z =
      ∑ i, z (ratMap D.X (b i)) • realDirection (w i) := by
    apply realCocharacters_ext
    intro χ
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, realDirection_ratMap, smul_eq_mul]
    simp only [w, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ h : H, ∑ i, z (ratMap D.X (b i)) * ((b.coord i ((h : D.X ≃ₗ[ℤ] D.X) χ) : ℤ) : ℝ) =
        z (ratMap D.X χ) := by
      intro h
      rw [← hz h h.2 χ, ← hrepr]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz' : z = (Fintype.card H : ℝ)⁻¹ • ∑ i, z (ratMap D.X (b i)) • realDirection (w i) := by
    rw [← key, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [hz']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨w i, hw i, rfl⟩

end LatticeDirection

namespace Chart

open Langlands.GroupScheme GeometricLie

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

local instance chartTorus_affine' {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section SpecialTorus

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

/-- The real cocharacters of the special torus as real cocharacters of the root datum. -/
def direction : RealTorusSpace.V T →ₗ[ℝ] RealCocharacters D :=
  latticeDirection T (C.restrict ha hs)

theorem direction_ratMap (v : RealTorusSpace.V T) (χ : D.X) :
    C.direction ha hs v (ratMap D.X χ) = RealTorusSpace.eval T (C.restrict ha hs χ) v :=
  latticeDirection_ratMap T _ v χ

/-- The real cocharacters of the special torus lie in the fixed apartment. -/
theorem direction_mem_flat {t : Transport R k} (ht : C.Realizes t) {V : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
    (v : RealTorusSpace.V T) : e.symm (C.direction ha hs v) ∈ t.flat e ∅ := by
  induction v using TensorProduct.inductionOn with
  | tmul s ν =>
    rw [direction, latticeDirection_tmul, map_smul]
    exact Submodule.smul_mem _ s
      ((C.inApartment_restrict ha hs ν).symm_realDirection_mem_flat ht e)
  | add v v' hv hv' => rw [map_add, map_add]; exact Submodule.add_mem _ hv hv'

/-- The real direction map factors through the chart torus over the separable closure. -/
theorem direction_eq_comp :
    C.direction ha hs = latticeDirection C.p.toSplitPinning.torus C.L.weight.toLinearMap ∘ₗ
      RealTorusSpace.cocharacterMapReal (C.torusFactor ha hs) ∘ₗ
        (cocharacterLattice.baseChange (algebraBaseMap F K) T).toIntLinearMap.baseChange ℝ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s ν
  simp only [direction, LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    RealTorusSpace.cocharacterMapReal_tmul, latticeDirection_tmul]
  congr 2
  ext χ
  rw [latticeCopairing_apply, latticeCopairing_apply]
  change _ = latticePairing _ _
    (RealTorusSpace.cocharacterMapInt (C.torusFactor ha hs)
      (cocharacterLattice.baseChange (algebraBaseMap F K) T ν))
  rw [RationalCocharacterLift.latticePairing_cocharacterMapInt_left, LinearEquiv.coe_toLinearMap,
    ← C.baseChange_restrict ha hs, latticePairing_baseChange]

/-- The real direction map of the special torus is injective. -/
theorem direction_injective : Function.Injective (C.direction ha hs) := by
  have hmono : Mono (CommGroupScheme.groupHom (C.torusFactor ha hs)).hom.hom.left := by
    have : IsClosedImmersion ((BC).map a).hom.hom.left :=
      ha.1.2.baseChange (algebraBaseMap F K)
    have h2 : Mono (C.torusFactorHom ha hs ≫ C.torusIncl).hom.hom.left := by
      rw [C.torusFactorHom_comp ha hs]; infer_instance
    have h3 : Mono ((C.torusFactorHom ha hs).hom.hom.left ≫ C.torusIncl.hom.hom.left) := h2
    change Mono (C.torusFactorHom ha hs).hom.hom.left
    exact mono_of_mono _ C.torusIncl.hom.hom.left
  rw [C.direction_eq_comp ha hs]
  refine (latticeDirection_injective _ C.p.toSplitPinning.isSplitTorus _
    C.L.weight.surjective).comp ((RealTorusSpace.cocharacterMapReal_injective _).comp ?_)
  simpa only [LinearMap.baseChange_eq_lTensor] using
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) _
      (ha.1.1.cocharacterLattice_baseChange_bijective (algebraBaseMap F K) T).1

/-- Values of homomorphisms out of a commutative group scheme commute. -/
theorem commute_comp_hom {S : Scheme.{u}} {T₀ : CommGroupScheme S} {H : GroupScheme S}
    (j : T₀.toGrp ⟶ H) {U : Over S} (p q : U ⟶ T₀.toGrp.X) :
    Commute (p ≫ j.hom.hom) (q ≫ j.hom.hom) := by
  show _ * _ = _ * _
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm p q]

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- The apartment weights of a cocharacter are unique. -/
theorem InApartment.weight_unique {C : Chart R P} {ψ : (GmF).toGrp ⟶ C.G}
    {w w' : D.X →ₗ[ℤ] ℤ} (hψ : C.InApartment ψ w) (hψ' : C.InApartment ψ w') : w = w' := by
  ext χ
  rw [← hψ.latticePairing_torusCocharacter χ, ← hψ'.latticePairing_torusCocharacter χ]
  rfl

variable {C} in
include ha hs in
/-- A cocharacter in the chart apartment commutes with the special torus. -/
theorem InApartment.commute_special {ψ : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ (GmF).toGrp.X)
    (y : U ⟶ T.toGrp.X) : Commute (x ≫ ψ.hom.hom) (y ≫ a.hom.hom) := by
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  have hψK : (BC).map ψ = (Gm.baseChangeIso (algebraBaseMap F K)).hom ≫
      CommGroupScheme.groupHom hψ.torusCocharacter ≫ C.torusIncl := by
    rw [← hψ.baseChangeCocharacter_eq, Dynamic.baseChangeCocharacter, Iso.hom_inv_id_assoc]
  have e1 : (Over.pullback (algebraBaseMap F K)).map (x ≫ ψ.hom.hom) =
      ((Over.pullback (algebraBaseMap F K)).map x ≫
        ((Gm.baseChangeIso (algebraBaseMap F K)).hom ≫
          CommGroupScheme.groupHom hψ.torusCocharacter).hom.hom) ≫ C.torusIncl.hom.hom := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map x ≫ q.hom.hom) hψK
  have e2 : (Over.pullback (algebraBaseMap F K)).map (y ≫ a.hom.hom) =
      ((Over.pullback (algebraBaseMap F K)).map y ≫ (C.torusFactorHom ha hs).hom.hom) ≫
        C.torusIncl.hom.hom := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map y ≫ q.hom.hom)
      (C.torusFactorHom_comp ha hs).symm
  apply (Over.pullback (algebraBaseMap F K)).map_injective
  rw [Functor.map_mul, Functor.map_mul, e1, e2]
  exact (commute_comp_hom C.torusIncl _ _).eq

variable {C} in
/-- **Descent to the special torus.** The apartment weights of a cocharacter in the chart
apartment are the pairing with the restricted characters of a cocharacter of the special
torus. -/
theorem InApartment.exists_cocharacter {ψ : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) :
    ∃ ν : cocharacterLattice T, latticeCopairing T (C.restrict ha hs) ν = w := by
  obtain ⟨f, hf⟩ := ha.exists_factor_of_commute isSplitTorus_gm ψ (hψ.commute_special ha hs)
  refine ⟨Additive.ofMul f, ?_⟩
  have h1 := C.inApartment_restrict ha hs (Additive.ofMul f)
  have h2 : CommGroupScheme.groupHom (Additive.ofMul f : cocharacterLattice T) ≫ a = ψ := hf
  rw [h2] at h1
  exact h1.weight_unique hψ

section Embedding

variable {t : Transport R k} (ht : C.Realizes t) {V : Type v} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- The real cocharacters of the special torus as vectors of the fixed apartment. -/
def flatDirection : RealTorusSpace.V T →ₗ[ℝ] t.flat e ∅ :=
  LinearMap.codRestrict _ (e.symm.toLinearMap ∘ₗ C.direction ha hs)
    (C.direction_mem_flat ha hs ht e)

theorem coe_flatDirection (v : RealTorusSpace.V T) :
    (C.flatDirection ha hs ht e v : V) = e.symm (C.direction ha hs v) := rfl

theorem flatDirection_injective : Function.Injective (C.flatDirection ha hs ht e) := by
  intro v v' h
  apply C.direction_injective ha hs
  apply e.symm.injective
  simpa only [coe_flatDirection] using congrArg Subtype.val h

include ht in
/-- **Surjectivity onto the fixed apartment.** If every integral pairing invariant under the
transport weights is the weight of a cocharacter in the chart apartment, then every vector of
the fixed apartment is a real cocharacter of the special torus. -/
theorem exists_direction_eq
    (hex : ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) →
      ∃ ψ : (GmF).toGrp ⟶ C.G, C.InApartment ψ w)
    {ℓ : V} (hℓ : ℓ ∈ t.flat e ∅) : ∃ v, C.direction ha hs v = e ℓ := by
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  have hHw : ∀ g ∈ H, ∃ τ, t.weight τ = g := fun g hg => by
    rw [← SetLike.mem_coe, hH] at hg
    exact hg
  have hmem := mem_span_realDirection_of_invariant H (z := e ℓ) (fun g hg χ => by
    obtain ⟨τ, rfl⟩ := hHw g hg
    simpa [ratMap] using hℓ.2 τ (ratMap D.X χ))
  have hsub : Submodule.span ℝ
      (realDirection '' {w : D.X →ₗ[ℤ] ℤ | ∀ h ∈ H, ∀ χ, w (h χ) = w χ}) ≤
        LinearMap.range (C.direction ha hs) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ψ, hψ⟩ := hex w (fun τ χ => hw _ (by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩) χ)
    obtain ⟨ν, hν⟩ := hψ.exists_cocharacter ha hs
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] ν, by rw [direction, latticeDirection_tmul, one_smul, hν]⟩
  exact hsub hmem

/-- The linear isomorphism of the real cocharacters of the special torus with the fixed
apartment. -/
def flatEquiv
    (hex : ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) →
      ∃ ψ : (GmF).toGrp ⟶ C.G, C.InApartment ψ w) :
    RealTorusSpace.V T ≃ₗ[ℝ] t.flat e ∅ :=
  LinearEquiv.ofBijective (C.flatDirection ha hs ht e)
    ⟨C.flatDirection_injective ha hs ht e, fun ℓ => by
      obtain ⟨v, hv⟩ := C.exists_direction_eq ha hs ht e hex ℓ.2
      exact ⟨v, Subtype.ext (by rw [coe_flatDirection, hv, LinearEquiv.symm_apply_apply])⟩⟩

theorem flatEquiv_pairing
    (hex : ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) →
      ∃ ψ : (GmF).toGrp ⟶ C.G, C.InApartment ψ w)
    (χ : D.X) (v : RealTorusSpace.V T) :
    e (C.flatEquiv ha hs ht e hex v : V) (ratMap D.X χ) =
      RealTorusSpace.eval T (C.restrict ha hs χ) v := by
  change e (C.flatDirection ha hs ht e v : V) _ = _
  rw [coe_flatDirection, LinearEquiv.apply_symm_apply, direction_ratMap]

end Embedding

end SpecialTorus

end Chart

end Langlands.Endoscopy.Weighted.Facet
