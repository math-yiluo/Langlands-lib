import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Aubert.General.SupportCategoryExactnessReduction
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Analysis.Local.SiegelSetMeasure

/-! # Central eigenspaces and normalized Jacquet restriction in a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CentralEigenspaceSplitting
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uG uH uV u

section Eigenspace

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

private def centralDifference (A : SmoothRep.{0, uG, uV} ℂ G) (z : G)
    (hz : ∀ g, z * g = g * z) (a : ℂ) : A ⟶ A :=
  SmoothRep.ofHom
    { toLinearMap := A.representation z - a • LinearMap.id
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change A.representation z (A.representation g v) - a • A.representation g v =
          A.representation g (A.representation z v - a • v)
        rw [map_sub, map_smul]
        congr 1
        rw [← Module.End.mul_apply, ← map_mul, hz g, map_mul, Module.End.mul_apply] }

private theorem centralDifference_apply (A : SmoothRep.{0, uG, uV} ℂ G) (z : G)
    (hz : ∀ g, z * g = g * z) (a : ℂ) (v : A) :
    SmoothRep.hom (centralDifference A z hz a) v = A.representation z v - a • v := rfl

private def eigenspaceIsoOfMapCentralDifference
    (R : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hR : Derivative.Mirabolic.MapsShortExactIntertwiners R)
    (A : SmoothRep.{0, uG, uV} ℂ G) (z : G) (hz : ∀ g, z * g = g * z)
    (z' : H) (hz' : ∀ h, z' * h = h * z') (a : ℂ)
    (hmap : ∀ v, SmoothRep.hom (R.map (centralDifference A z hz a)) v =
      (R.obj A).representation z' v - a • v) :
    let E := eigenSubrep A.representation z hz a
    let E' := eigenSubrep (R.obj A).representation z' hz' a
    R.obj (A.subrepresentation E) ≅ (R.obj A).subrepresentation E' := by
  let E := eigenSubrep A.representation z hz a
  let E' := eigenSubrep (R.obj A).representation z' hz' a
  let j := A.subtype E
  let d := centralDifference A z hz a
  have hex : Function.Exact (SmoothRep.hom j) (SmoothRep.hom d) := by
    intro v
    rw [centralDifference_apply, sub_eq_zero, ← mem_eigenSubrep (hz := hz)]
    constructor
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact hw
  have hExactR : ExactnessDetection.MapsShortExact R := fun f q h => by
    obtain ⟨hf, hx, hq⟩ := hR _ _ _ f q h.1 h.2.1 h.2.2
    exact ⟨hf, hq, hx⟩
  have he := ExactnessDetection.map_exact R hExactR j d hex
  let f := SmoothRep.hom (R.map j)
  have hfinj : Function.Injective f :=
    ExactSmoothTransport.map_injective R hR j (A.subtype_injective E)
  have hfE (v : R.obj (A.subrepresentation E)) : f v ∈ E' := by
    have hv := he.apply_apply_eq_zero v
    rw [hmap, sub_eq_zero] at hv
    exact mem_eigenSubrep.mpr hv
  let g : (R.obj (A.subrepresentation E)).representation.IntertwiningMap
      ((R.obj A).subrepresentation E').representation :=
    { toLinearMap := f.toLinearMap.codRestrict E'.toSubmodule hfE
      isIntertwining' := fun t => by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact f.isIntertwining _ _ t v }
  refine SmoothRep.mkIso (g.ofBijective ⟨fun x y h => hfinj (congrArg Subtype.val h), ?_⟩)
  intro x
  have hx : SmoothRep.hom (R.map d) x.val = 0 := by
    rw [hmap, sub_eq_zero]
    exact mem_eigenSubrep.mp x.property
  obtain ⟨v, hv⟩ := (he x.val).mp hx
  exact ⟨v, Subtype.ext hv⟩

end Eigenspace

section CentralAction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {U M : Subgroup G} (hU : IsClosed (U : Set G))
  (hMU : M ≤ Subgroup.normalizer (U : Set G))

private theorem normalizedJacquet_map_centralDifference
    (X : SmoothRep.{0, uG, uV} ℂ G) (z : M) (hz : ∀ g : G, (z : G) * g = g * (z : G)) (a : ℂ)
    (v : (normalizedJacquetFunctor U M hU hMU).obj X) :
    SmoothRep.hom ((normalizedJacquetFunctor U M hU hMU).map (centralDifference X z.val hz a)) v =
      ((normalizedJacquetFunctor U M hU hMU).obj X).representation z v - a • v := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective X.representation U 1 v
  have hmodulus : HaarModulus.closedRestrictCharacter U hU M hMU z = 1 :=
    SiegelSetMeasure.closedNormalizerCharacter_eq_one_of_commute hU
      ⟨z.val, hMU z.property⟩ (fun u _ => hz u)
  have hinv : HaarModulus.closedInverseHalfCharacter U hU M hMU z = 1 :=
    (Jacquet.inverseHalfCharacter_eq_one _ _).mpr hmodulus
  rw [normalizedJacquetFunctor_map_mk, centralDifference_apply, normalizedJacquetFunctor_obj_apply,
    hinv, Units.val_one, one_smul, map_sub, map_smul]
  rfl

end CentralAction

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- Jacquet restriction commutes with the eigenspace of a central element of the coarse covered
Levi lying in the finer covered Levi. Its conjugation modulus on the relative radical is one. -/
def kpLeviJacquet_eigenspaceIso {I J : Finset (Fin (r - 1))} (hIJ : I ⊆ J)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (z : kpStandardLevi σ I)
    (hz : ∀ g : kpStandardLevi σ J,
      Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z * g =
        g * Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z) (a : ℂ) :
    letI := D.topology
    let R := kpLeviJacquet σ D hn hIJ
    let zJ := Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z
    let hzI : ∀ g : kpStandardLevi σ I, z * g = g * z := fun g => Subtype.ext
      (congrArg (fun x : kpStandardLevi σ J => (x : σ.Extension))
        (hz (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) g)))
    R.obj (X.subrepresentation (eigenSubrep X.representation zJ hz a)) ≅
      (R.obj X).subrepresentation (eigenSubrep (R.obj X).representation z hzI a) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let R := kpLeviJacquet σ D hn hIJ
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ)
  let U := (kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)
  have hU : IsClosed (U : Set (kpStandardLevi σ J)) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  exact eigenspaceIsoOfMapCentralDifference R (kpLeviJacquet_isExact σ D hn hIJ) X
    (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z) hz z _ a
    (normalizedJacquet_map_centralDifference hU h.levi_le_normalizer X (e.symm z) hz a)

end Cover

end Langlands.KazhdanPatterson
