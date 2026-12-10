import Langlands.Representation.RealReductive.LanglandsClassification.InducedLeadingCoefficients
import Langlands.Representation.RealReductive.LanglandsClassification.HilbertQuotientCoefficientTransfer
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary

/-!
# A leading coefficient shared through a Langlands quotient

Two induced representations with a common irreducible quotient share a
coefficient with a nonzero leading limit for the first inducing datum.
-/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Archimedean Topology
open scoped InnerProductSpace

namespace Langlands.RealReductive

open private isUnitary_of_temperedInducing exists_ne_zero_harishChandra_mem
  eq_zero_of_irreducible_orbit_inner from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A coefficient of the second induction has the normalized ray limits
for both data when they share an irreducible quotient. Its first limit
is nonzero for some Levi argument. -/
def CommonLanglandsQuotientLeadingCoefficientStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' →
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y →
    let π' := P'.normalizedInduction σ' ν'
    ∃ (x' y' : harishChandraSpace R π'.toFrechet) (b z : σ.Space) (b' z' : σ'.Space),
      let f := fun g : G => @inner ℂ π'.Space _ y'.val (π'.action g x'.val)
      (∃ m : P.zeroLeviSubgroup, ⟪z, σ.action m b⟫_ℂ ≠ 0) ∧
      (∀ (m : P.zeroLeviSubgroup) (H : P.splitPart), (∀ α ∈ P.positiveRoots, 0 < α H) →
        Tendsto
          (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
            f ((P.splitPartExp (t • H) : G) * (m : G)))
          atTop (𝓝 ⟪z, σ.action m b⟫_ℂ)) ∧
      (∀ (m' : P'.zeroLeviSubgroup) (H' : P'.splitPart), (∀ α ∈ P'.positiveRoots, 0 < α H') →
        Tendsto
          (fun t : ℝ => Complex.exp ((P'.rho (t • H') : ℂ) - ν' (t • H')) *
            f ((P'.splitPartExp (t • H') : G) * (m' : G)))
          atTop (𝓝 ⟪z', σ'.action m' b'⟫_ℂ))

theorem commonLanglandsQuotientLeadingCoefficient :
    CommonLanglandsQuotientLeadingCoefficientStatement.{u, v, w} R := by
  classical
  intro hBasic hIntertwining hLimit hR P σ ν P' σ' ν' Y hData hData' hQ hQ'
  let π := P.normalizedInduction σ ν
  let π' := P'.normalizedInduction σ' ν'
  let V := π.toFrechet
  let V' := π'.toFrechet
  obtain ⟨hY, ρ, d, hHC, q, hq, hSurj⟩ := hQ
  obtain ⟨_, ρ', d', hHC', q', hq', hSurj'⟩ := hQ'
  let X := GKModule.ofRepresentation V ρ d hHC
  change X.Space →ₗ[ℂ] Y.Space at q
  change X.IsIntertwiner Y q at hq
  obtain ⟨_, hA⟩ := (hBasic 𝔸 G R P hR).2.2 σ (isUnitary_of_temperedInducing P σ hData.1) hData.1.1
  obtain ⟨_, hA'⟩ := (hBasic 𝔸 G R P' hR).2.2 σ' (isUnitary_of_temperedInducing P' σ' hData'.1) hData'.1.1
  have hadm : IsAdmissibleLC V.action R.maximalCompact := (hA ν).1
  have hadm' : IsAdmissibleLC V'.action R.maximalCompact := (hA' ν').1
  have hUnitary := normalizedInductionCompactUnitary (R := R) P σ ν
  have hUnitary' := normalizedInductionCompactUnitary (R := R) P' σ' ν'
  obtain ⟨b, z, ⟨x, hx⟩, hTest, hRay⟩ :=
    inducedLeadingCoefficients (R := R) hIntertwining hLimit hR P σ ν hData
  obtain ⟨b', z', _, _, hRay'⟩ :=
    inducedLeadingCoefficients (R := R) hIntertwining hLimit hR P' σ' ν' hData'
  let : Nontrivial Y.Space := hY.1
  have hqNe : q ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_ne (0 : Y.Space)
    obtain ⟨x₀, rfl⟩ := hSurj a
    intro he
    exact ha (he ▸ LinearMap.zero_apply x₀)
  let L : Submodule ℂ V.Space :=
    (q.ker.map (harishChandraSpace R V).subtype).topologicalClosure
  have hL : IsClosed (L : Set V.Space) := Submodule.isClosed_topologicalClosure _
  have hLNe : L ≠ ⊤ := by
    intro he
    have hComap : L.comap (harishChandraSpace R V).subtype = q.ker :=
      topologicalClosure_map_comap_eq hadm hHC q.ker hq.stableKernel.prop.1
    rw [he, Submodule.comap_top] at hComap
    exact hqNe (LinearMap.ker_eq_top.mp hComap.symm)
  have hLG : ∀ (g : G), ∀ a ∈ L, V.action g a ∈ L :=
    topologicalClosure_map_invariant hadm hHC q.ker hq.stableKernel.prop.1 hq.stableKernel.prop.2
  let : NormedAddCommGroup V.Space := π.normedAddCommGroup
  let : InnerProductSpace ℂ V.Space := π.innerProductSpace
  have hOrthNe : Lᗮ ≠ ⊥ := by
    intro he
    have h : Lᗮᗮ = L.topologicalClosure :=
       @Submodule.orthogonal_orthogonal_eq_closure ℂ V.Space _ _ _ L π.completeSpace
    rw [he, Submodule.bot_orthogonal_eq_top] at h
    have hClosed : L.topologicalClosure = L :=
      le_antisymm (L.topologicalClosure_minimal le_rfl hL) L.le_topologicalClosure
    exact hLNe (hClosed.symm.trans h.symm)
  have hOrthK (k : R.maximalCompact) (y : V.Space) (hy : y ∈ Lᗮ) :
      V.action (k : G) y ∈ Lᗮ := by
    apply (L.mem_orthogonal' _).mpr
    intro a ha
    have h : ⟪V.action (k : G) y, V.action (k : G) (V.action ((k : G)⁻¹) a)⟫_ℂ =
        ⟪y, V.action ((k : G)⁻¹) a⟫_ℂ := hUnitary k y _
    have hInv : V.action (k : G) (V.action ((k : G)⁻¹) a) = a := by
      change (V.action (k : G) * V.action ((k : G)⁻¹)) a = a
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hInv] at h
    exact h.trans (L.inner_left_of_mem_orthogonal (hLG _ _ ha) hy)
  obtain ⟨y, hy, hyNe⟩ :=
    exists_ne_zero_harishChandra_mem V hadm Lᗮ L.isClosed_orthogonal hOrthNe hOrthK
  obtain ⟨k, hk⟩ := hTest y hyNe
  let y₁ := harishChandraKAction R V k y
  have hy₁ : y₁.val ∈ Lᗮ := by
    change (harishChandraKAction R V k y).val ∈ Lᗮ
    rw [(isHarishChandraModuleOf_harishChandra R V).1]
    exact hOrthK k y.val hy
  have hAnn (a : harishChandraSpace R V) (ha : q a = 0) :
      @inner ℂ π.Space _ y₁.val a.val = 0 := by
    change X.Space at a
    have haKer : a ∈ q.ker := LinearMap.mem_ker.mpr ha
    have haL : a.val ∈ L :=
      Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem haKer)
    exact L.inner_left_of_mem_orthogonal haL hy₁
  obtain ⟨y', hEq⟩ := hilbertQuotientCoefficientTransfer (R := R)
    π π' ρ d hHC ρ' d' hHC' Y q q' hq hq' hSurj hadm hadm' hUnitary hUnitary' y₁ hAnn
  obtain ⟨x', hx'⟩ := hSurj' (q x)
  refine ⟨x', y', b x, z y₁, b' x', z' y', ?_, ?_, hRay' x' y'⟩
  · by_contra! h
    exact hk (eq_zero_of_irreducible_orbit_inner σ hData.1.1 hx h)
  · intro m H hH
    refine (hRay x y₁ m H hH).congr (fun t => ?_)
    rw [hEq x x' hx'.symm]

end Langlands.RealReductive
