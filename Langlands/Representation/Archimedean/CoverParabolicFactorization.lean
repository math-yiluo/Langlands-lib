import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture
import Langlands.Representation.Archimedean.CoverOppositeCell
import Langlands.Representation.RealReductive.InductionExtension

/-! # Compact and parabolic factors on a finite central cover -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)

include hp in
/-- Every element of the linear nilradical has a lift in the subgroup generated
by the lifted nilradical exponentials. -/
theorem map_coverN_eq_nilradicalSubgroup :
    (P.coverN p).map p = P.nilradicalSubgroup := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩
    exact P.project_coverN_mem_nilradicalSubgroup p hp hn
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact ⟨R.coverExp p Y, Subgroup.subset_closure ⟨Y, hY, rfl⟩,
      R.project_coverExp p hp Y⟩

/-- The split coordinate of a lifted parabolic element is the split logarithm
of the Levi factor of its projection. -/
def coverParabolicSplitCoordinate (s : P.coverContractingParabolic p) : P.splitPart :=
  P.splitCoord (P.inducingLevi ⟨p s.val, s.property⟩)

include hp

omit [IsTopologicalGroup E] in
theorem continuous_coverParabolicSplitCoordinate :
    Continuous (P.coverParabolicSplitCoordinate p) :=
  (P.continuous_splitCoord.comp P.continuous_inducingLevi).comp
    ((hp.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The preimage of the inducing subgroup is the product of the lifted zero
Levi, the split component, and the lifted nilradical. -/
theorem exists_coverMAN (s : P.coverContractingParabolic p) :
    ∃ (m : P.coverM p) (n : P.coverN p),
      (s : E) = (m : E) * P.coverA p (P.coverParabolicSplitCoordinate p s) * (n : E) := by
  let t : P.inducingSubgroup := ⟨p s.val, s.property⟩
  obtain ⟨z, hz, n₀, hn₀, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup t.property
  let z' : P.leviSubgroup := ⟨z, hz⟩
  have hL : P.inducingLevi t = z' := Subtype.ext (P.inducingLevi_eq hz hn₀ hzn)
  let X := P.coverParabolicSplitCoordinate p s
  have hX : X = P.splitCoord z' := congrArg P.splitCoord hL
  let m₀ : P.zeroLeviSubgroup := P.zeroLeviPart z'
  have ha : p (P.coverA p X) = (P.splitPartExp X : G) := by
    change p (R.coverExp p ⟨X, P.splitPart_le X.property⟩) = _
    rw [R.project_coverExp p hp, P.coe_splitPartExp]
  have hza : (m₀ : G) * p (P.coverA p X) = z := by
    rw [ha, hX]
    exact P.zeroLeviPart_mul_splitPartExp z'
  have hn : n₀ ∈ (P.coverN p).map p := (P.map_coverN_eq_nilradicalSubgroup p hp).symm ▸ hn₀
  obtain ⟨n, hN, hpN⟩ := hn
  let m := (s : E) * n⁻¹ * (P.coverA p X)⁻¹
  have hpm : p m = m₀.val := by
    change p (s.val * n⁻¹ * (P.coverA p X)⁻¹) = _
    rw [map_mul, map_mul, map_inv, map_inv, hpN, ← show z * n₀ = p s.val from hzn,
      mul_inv_cancel_right, ← hza, mul_inv_cancel_right]
  let m' : P.coverM p := ⟨m, by
    change p m ∈ P.zeroLeviSubgroup
    rw [hpm]
    exact m₀.property⟩
  refine ⟨m', ⟨n, hN⟩, ?_⟩
  change s.val = s.val * n⁻¹ * (P.coverA p X)⁻¹ * P.coverA p X * n
  rw [inv_mul_cancel_right, inv_mul_cancel_right]

omit [IsTopologicalGroup E] in
/-- A compact factor and a parabolic factor suffice on the cover. The compact
factor absorbs the discrepancy between the chosen lifts. -/
theorem exists_coverCompact_mul_parabolic (g : E) :
    ∃ (k : R.coverMaximalCompact p) (s : P.coverContractingParabolic p), g = (k : E) * (s : E) := by
  obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing (p g)
  obtain ⟨s', hps⟩ := hp.surjective (s : G)
  have hs : s' ∈ P.coverContractingParabolic p := by
    change R.toUnits (p s') ∈ P.parabolicUnits
    rw [hps]
    exact s.property
  have hk : g * s'⁻¹ ∈ R.coverMaximalCompact p := by
    change p (g * s'⁻¹) ∈ R.maximalCompact
    rw [map_mul, map_inv, hps, ← hks, mul_inv_cancel_right]
    exact k.property
  exact ⟨⟨g * s'⁻¹, hk⟩, ⟨s', hs⟩, (inv_mul_cancel_right g s').symm⟩

/-- The compact factor and the three parabolic factors exist for every
parabolic pair, without a minimality condition. -/
theorem exists_coverKMAN (g : E) :
    ∃ (k : R.coverMaximalCompact p) (m : P.coverM p) (X : P.splitPart) (n : P.coverN p),
      g = (k : E) * (m : E) * P.coverA p X * (n : E) := by
  obtain ⟨k, s, hs⟩ := P.exists_coverCompact_mul_parabolic p hp g
  obtain ⟨m, n, h⟩ := P.exists_coverMAN p hp s
  exact ⟨k, m, P.coverParabolicSplitCoordinate p s, n, by rw [hs, h]; simp only [mul_assoc]⟩

/-- The inverse image of a compact set under compact-parabolic multiplication
is compact. -/
theorem isProperMap_coverCompact_mul_parabolic :
    IsProperMap (fun x : R.coverMaximalCompact p × P.coverContractingParabolic p =>
      (x.1 : E) * (x.2 : E)) := by
  have hP : IsClosed (P.coverContractingParabolic p : Set E) :=
    P.isClosed_inducingSubgroup.preimage hp.isLocalHomeomorph.continuous
  have hK : IsCompact (R.coverMaximalCompact p : Set E) :=
    hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  have hproper := isProperMap_mul_subgroups hP hK
  let e : (R.coverMaximalCompact p × P.coverContractingParabolic p) ≃ₜ
      (P.coverContractingParabolic p × R.coverMaximalCompact p) :=
    ((Homeomorph.inv _).prodCongr (Homeomorph.inv _)).trans (Homeomorph.prodComm _ _)
  have he : (fun x : R.coverMaximalCompact p × P.coverContractingParabolic p =>
      (x.1 : E) * (x.2 : E)) =
      Homeomorph.inv E ∘ ((fun x : P.coverContractingParabolic p × R.coverMaximalCompact p =>
        (x.1 : E) * (x.2 : E)) ∘ e) := by
    funext x
    change (x.1 : E) * (x.2 : E) = ((x.2 : E)⁻¹ * (x.1 : E)⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv, inv_inv]
  rw [he]
  exact (Homeomorph.inv E).isProperMap.comp (hproper.comp e.isProperMap)

/-- Normalized smooth sections of any parabolic are determined on the lifted
maximal compact subgroup. -/
theorem inducedCompactRestriction_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (σ : P.coverM p →* (V →L[ℂ] V)) (ν : P.ComplexDual) :
    Function.Injective (inducedCompactRestriction p P σ ν) := by
  intro F F' h
  apply Subtype.ext
  funext g
  obtain ⟨k, m, X, n, rfl⟩ := P.exists_coverKMAN p hp g
  rw [F.property.2 k m X n, F'.property.2 k m X n]
  exact congrArg (fun v => Complex.exp (-(ν X + (P.rho X : ℂ))) • σ m⁻¹ v) (congrFun h k)

end Langlands.RealReductive.ParabolicPair
