import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.Geometry.Building.DepthZero.ReductiveSpecialFibreRoots
import Langlands.Geometry.Building.CentralIsogenyTranslation

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ApartmentEmbedding

open ValuationBuildingData

section Central

variable {S : Scheme.{u}} {G H M : GroupScheme S} {A : CommGroupScheme S}

/-- If `m : M ⟶ H` represents the centralizer of `a ≫ e`, then any factorization `e_M` of `e`
through `m` makes `a ≫ e_M` central in `M`. -/
theorem isCentral_comp_of_isRepresentedBy {a : A.toGrp ⟶ G} {e : G ⟶ H} {m : M ⟶ H}
    (hm : (torusCentralizer (a ≫ e)).IsRepresentedBy m) {eM : G ⟶ M} (he : eM ≫ m = e) :
    IsCentral (a ≫ eM) := by
  have := hm.1
  intro T x T' b w
  have hw : w ≫ m.hom.hom ∈ (torusCentralizer (a ≫ e)).carrier T' := by
    rw [← hm.2]
    exact ⟨w, rfl⟩
  have hc := hw T' (𝟙 _) (b ≫ x)
  change (b ≫ x ≫ (a ≫ eM).hom.hom) * w = w * (b ≫ x ≫ (a ≫ eM).hom.hom)
  apply (cancel_mono m.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp]
  have hae : (a ≫ eM).hom.hom ≫ m.hom.hom = (a ≫ e).hom.hom := by
    rw [← he, Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom, Category.assoc]
  simp only [Category.assoc, hae, Category.id_comp] at hc ⊢
  exact hc.eq.symm

end Central

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] in
/-- `(f ≫ g)_* = g_* ∘ f_*` on real cocharacter spaces. -/
theorem cocharacterMapReal_comp_apply {A T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ T) (g : T ⟶ T') (w : V A) :
    cocharacterMapReal (f ≫ g) w = cocharacterMapReal g (cocharacterMapReal f w) := by
  induction w using TensorProduct.inductionOn with
  | tmul r c => simp only [cocharacterMapReal_tmul, Category.assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `φ_* : V(S) → V(S')` maps the common kernel of the roots of `(G, S)` into the common kernel
of the roots of `(M, S')`, when `S` contains the image of a central split torus `a_G` of `G`
whose image in `M` is central, with cocharacters spanning that kernel. -/
theorem cocharacterMapReal_mem_rootAnnihilator (hG : IsConnectedReductive G)
    (hM : IsConnectedReductive M) {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {aG : A.toGrp ⟶ G} (haG : IsSplitComponent aG) (hcen : IsCentral (aG ≫ eM))
    (hφ : IsChartTorusMap BG BM eM 1 h φ) {v : V BG.S} (hv : v ∈ rootAnnihilator BG.i) :
    cocharacterMapReal φ v ∈ rootAnnihilator BM.i := by
  have : Smooth M.X.hom := hM.smooth
  obtain ⟨f, hf, -, -, hrange, -, -⟩ :=
    (relativeSplitCentralDirections F G hG BG.S BG.i BG.isMaximalSplitTorus).2.2.2.2.2.2
      A aG haG
  have hA : IsSplitTorus A.toGrp := haG.isCentralSplitTorus.1.1
  have hv' : v ∈ (cocharacterMapReal f).range := by
    rw [hrange]
    exact hv
  obtain ⟨w, rfl⟩ := hv'
  have hcc : IsCentral (CommGroupScheme.groupHom (f ≫ φ) ≫ BM.i) := by
    have h1 : (CommGroupScheme.groupHom (f ≫ φ) ≫ BM.i) ≫ (M.innerIso h).hom =
        (aG ≫ eM) ≫ (M.innerIso h).hom := by
      rw [hcen.comp_innerIso_hom, ← hf, Category.assoc (CommGroupScheme.groupHom f), hφ.comp_eq,
        groupHom_comp']
      simp only [Category.assoc]
    rw [cancel_mono] at h1
    rw [h1]
    exact hcen
  rw [← cocharacterMapReal_comp_apply, mem_rootAnnihilator]
  intro b hb
  rw [eval_cocharacterMapReal, root_restrict_eq_zero_of_isCentral BM.i (f ≫ φ) hA hcc hb,
    eval_zero_char]

/-- Conversely, if `φ_* v` lies in the common kernel of the roots of `(M, S')`, then `v` lies in
the common kernel of the roots of `(G, S)`: every root of `(G, S)` is the restriction along `φ`
of a root of `(M, S')`. -/
theorem mem_rootAnnihilator_of_cocharacterMapReal_mem (hM : IsConnectedReductive M)
    [Mono eM.hom.hom] (hφ : IsChartTorusMap BG BM eM 1 h φ) {v : V BG.S}
    (hv : cocharacterMapReal φ v ∈ rootAnnihilator BM.i) : v ∈ rootAnnihilator BG.i := by
  have : Smooth M.X.hom := hM.smooth
  rw [mem_rootAnnihilator] at hv ⊢
  intro a ha
  have h1 : a ∈ roots (BG.i ≫ eM) := roots_subset_comp eM BG.i ha
  rw [hφ.comp_eq] at h1
  obtain ⟨-, χ, hχ, rfl⟩ := (mem_roots_comp_iff BM.isMaximalSplitTorus.isSplitSubtorus.1
    BG.isMaximalSplitTorus.isSplitSubtorus.1 φ (BM.i ≫ (M.innerIso h).hom) a).1 h1
  rw [roots_comp_iso_hom] at hχ
  rw [← eval_cocharacterMapReal]
  exact hv χ hχ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The only vector of `TranslationSpace i` fixed by every element of the normalizer is `0`:
a reflection representative of a root `α` changes the sign of `α`. -/
theorem eq_zero_of_forall_translationAction_eq {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] (R : RelativeRootReflectionData i)
    (t : TranslationSpace i) (ht : ∀ n : normalizerPoints i, translationAction i n t = t) :
    t = 0 := by
  induction t using Submodule.Quotient.induction_on with
  | H v =>
  rw [Submodule.Quotient.mk_eq_zero, mem_rootAnnihilator]
  intro a ha
  let n := R.representative ⟨a, ha⟩
  have hna : weylAction i n (-a) = a := by
    rw [map_neg, R.action ⟨a, ha⟩ a, R.pair_self ⟨a, ha⟩]
    abel
  have hninv : weylAction i n⁻¹ a = -a := by
    have h3 : weylAction i n⁻¹ (weylAction i n (-a)) = -a := by
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [hna] at h3
  have h := ht n
  rw [translationAction_mk, Submodule.Quotient.eq, mem_rootAnnihilator] at h
  have h2 := h a ha
  rw [map_sub, eval_normalizer_smul, hninv, eval_neg_char] at h2
  linarith

end Langlands.Geometry.Building.ApartmentEmbedding
