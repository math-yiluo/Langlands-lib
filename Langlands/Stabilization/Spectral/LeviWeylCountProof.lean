import Langlands.Stabilization.Spectral.LeviWeylCount
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.SemistandardWeylConjugacyCoverageProof
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.TitsStandardParabolic
import Langlands.GroupScheme.Rational.StandardLeviNormalizerQuotientProof
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # The rational normalizer and the semistandard Levi count -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi GaloisPointComparison

namespace LeviWeyl

section Indices

variable {Γ Δ : Type} [Group Γ] [Group Δ]

private theorem image_index (L : Subgroup Γ) (f : Γ →* Δ) (hf : Function.Injective f) :
    weylOrder f.range (L.map f) = L.relIndex (Subgroup.normalizer L) := by
  have hle : L.map f ≤ f.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have h := Subgroup.comap_normalizer_eq_of_le_range hle
  rw [Subgroup.comap_map_eq_self_of_injective hf] at h
  have h' := congrArg (Subgroup.map f) h
  rw [Subgroup.map_comap_eq] at h'
  rw [weylOrder, inf_comm, h', Subgroup.relIndex_map_map_of_injective _ _ hf]

/-- The torus normalizer meets every right Levi coset in the Levi normalizer. -/
private theorem stabilizer_index (L N : Subgroup Γ)
    (h : ∀ g ∈ Subgroup.normalizer L, ∃ m ∈ L, g * m ∈ N) :
    L.relIndex (Subgroup.normalizer L ⊓ N) = L.relIndex (Subgroup.normalizer L) := by
  let Q := Subgroup.normalizer (L : Set Γ)
  let S := (Q ⊓ N).subgroupOf Q
  have heq : S ⊔ L.subgroupOf Q = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨m, hm, hgm⟩ := h g.val g.property
    let u : Q := ⟨m, L.le_normalizer hm⟩
    have h1 : g * u ∈ S := ⟨(g * u).property, hgm⟩
    have h2 : u ∈ L.subgroupOf Q := hm
    simpa only [mul_inv_cancel_right] using
      (S ⊔ L.subgroupOf Q).mul_mem (Subgroup.mem_sup_left h1)
        (Subgroup.mem_sup_right ((L.subgroupOf Q).inv_mem h2))
  change L.relIndex (Q ⊓ N) = L.relIndex Q
  rw [← Subgroup.relIndex_subgroupOf (show Q ⊓ N ≤ Q from inf_le_left)]
  change (L.subgroupOf Q).relIndex S = (L.subgroupOf Q).index
  rw [← Subgroup.relIndex_sup_right S (L.subgroupOf Q), heq, Subgroup.relIndex_top_right]

private theorem order_identity (C L N : Subgroup Γ) (hCL : C ≤ L)
    (h : ∀ g ∈ Subgroup.normalizer L, ∃ m ∈ L, g * m ∈ N) :
    C.relIndex N = (Subgroup.normalizer L).relIndex N * C.relIndex (N ⊓ L) *
      L.relIndex (Subgroup.normalizer L) := by
  have h1 := Subgroup.relIndex_inf_mul_relIndex L (Subgroup.normalizer L) N
  rw [inf_eq_left.mpr L.le_normalizer, stabilizer_index L N h] at h1
  have h2 := Subgroup.relIndex_inf_mul_relIndex C L N
  rw [inf_eq_left.mpr hCL, inf_comm L N, ← h1] at h2
  exact h2.symm.trans (by ac_rfl)

private theorem map_conj_mul (L : Subgroup Γ) (g m : Γ) (hm : m ∈ L) :
    L.map (MulAut.conj (g * m)).toMonoidHom = L.map (MulAut.conj g).toMonoidHom := by
  have he : (MulAut.conj (g * m)).toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp (MulAut.conj m).toMonoidHom := by
    ext x
    simp [mul_assoc]
  have hm' : L.map (MulAut.conj m).toMonoidHom = L :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (L.le_normalizer hm)
  rw [he, ← Subgroup.map_map, hm']

end Indices

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

local notation "tG" => X.r.data.i
local notation "jM" => X.l ≫ X.p
local notation "LF" => standardLeviPoints tG X.r.data.ν X.r.data.J
local notation "NF" => normalizerPoints tG
local notation "CF" => centralizerPoints tG

private theorem adjust (g : rationalPoints G)
    (hg : CF ≤ (LF).map (MulAut.conj g).toMonoidHom) :
    ∃ m ∈ LF, g * m ∈ NF := by
  let T := X.r.data.T
  let A := tG ≫ (G.innerIso g⁻¹).hom
  have hi := X.r.isCompatible.maximalSplit
  have hc : IsClosedSubgroup (jM) := X.r.isCompatible.levi.isClosedSubgroup.comp
    X.r.isCompatible.parabolic.isClosedSubgroup
  have hrep : (standardLevi tG X.r.data.ν X.r.data.J).IsRepresentedBy (jM) :=
    ⟨hc.mono_overHom, X.r.isCompatible.levi_eq⟩
  have ht := hi.isSplitSubtorus.1.isConnectedReductive
  let := ht.smooth
  let := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ T.toGrp.X.hom
  have hle : SubgroupFunctor.range A ≤ SubgroupFunctor.range (jM) := by
    apply SubgroupFunctor.range_le_of_dense_rationalPoints
      (reductiveRationalPointDensity F T.toGrp ht) hc
    rw [hrep.2]
    intro x hx
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have htC : t ≫ (tG).hom.hom ∈ CF := by
      rw [← torusCentralizer_carrier_base]
      exact range_le_torusCentralizer tG _ ⟨t, rfl⟩
    obtain ⟨y, hy, he⟩ := hg htC
    change g * y * g⁻¹ = t ≫ (tG).hom.hom at he
    change t ≫ A.hom.hom ∈ LF
    rw [show t ≫ A.hom.hom = g⁻¹ * (t ≫ (tG).hom.hom) * (g⁻¹)⁻¹ by
      rw [← StandardLeviNormalizerQuotient.comp_innerIso_hom_base]
      simp only [A, Grp.comp_hom_hom, Category.assoc], ← he]
    rw [show g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ = y by group]
    exact hy
  rw [hrep.2] at hle
  have hiL := (range_le_torusCentralizer tG).trans
    (torusCentralizer_le_standardLevi tG X.r.data.ν X.r.data.J)
  obtain ⟨iM, _, hiM⟩ := hi.exists_lift hrep hc hiL
  obtain ⟨s, _, hs⟩ := (hi.comp_iso (G.innerIso g⁻¹)).exists_lift hrep hc hle
  obtain ⟨m, hm⟩ := exists_mul_mem_normalizerPoints_of_closedSubgroup
    X.r.isCompatible.levi.isConnectedReductive (jM) hc tG hi iM hiM s g⁻¹ hs
  have hmL : m ≫ (jM).hom.hom ∈ LF := by
    unfold standardLeviPoints
    rw [← hrep.2]
    exact SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩
  exact ⟨_, (LF).inv_mem hmL, by simpa only [mul_inv_rev, inv_inv] using (NF).inv_mem hm⟩

private def principal : rationalPoints G →* AdelicGroupPoints F G :=
  (rational F G).comp (rationalCoeffEquiv F G).toMonoidHom

private theorem principal_range : (principal (F := F) (G := G)).range = rationalSubgroup F G := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F G x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (rationalCoeffEquiv F G).surjective y
    exact ⟨x, rfl⟩

private theorem principal_levi :
    (LF).map principal = parabolicLeviRationalImage F X.p X.l := by
  have h (x : rationalPoints M) :
      principal (rationalPoints.map (jM) x) =
        map F M G (jM) (rational F M (rationalCoeffEquiv F M x)) := by
    change rational F G (rationalCoeffEquiv F G (rationalPoints.map (jM) x)) = _
    rw [rationalCoeffEquiv_map]
    exact DFunLike.congr_fun (rational_naturality F M (jM)) _
  unfold standardLeviPoints
  rw [← X.r.isCompatible.levi_eq]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨rationalCoeffEquiv F M x, (h x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (rationalCoeffEquiv F M).surjective y
    exact ⟨_, ⟨x, rfl⟩, h x⟩

private theorem normalizer_order : normalizerOrder X = (LF).relIndex (Subgroup.normalizer LF) := by
  have hf : Function.Injective (principal (F := F) (G := G)) :=
    (rational_injective F G).comp (rationalCoeffEquiv F G).injective
  rw [normalizerOrder, nat_card_weylGroup, ← principal_range, ← principal_levi X]
  exact image_index _ _ hf

private theorem count :
    ambientOrder X = orbitSize X * internalOrder X * normalizerOrder X := by
  rw [normalizer_order]
  apply order_identity CF LF NF (centralizerPoints_le_standardLeviPoints _ _ _)
  intro g hg
  apply adjust X g
  have h : (LF).map (MulAut.conj g).toMonoidHom = LF :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  rw [h]
  exact centralizerPoints_le_standardLeviPoints _ _ _

end LeviWeyl

open LeviWeyl

/-- The torus normalizer covers the semistandard conjugates and yields the Weyl count. -/
theorem leviWeylCount : LeviWeylCountStatement := by
  intro F _ _ G _ _ _ D M _ _ X
  refine ⟨?_, LeviWeyl.count X⟩
  intro g hg
  obtain ⟨m, hm, hn⟩ := LeviWeyl.adjust X g hg
  exact ⟨g * m, hn, (LeviWeyl.map_conj_mul _ g m hm).symm⟩

end Langlands.Stabilization.Spectral
