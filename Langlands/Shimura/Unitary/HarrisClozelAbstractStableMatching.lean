import Langlands.Shimura.Unitary.HarrisClozelStableFibreClasses

/-! # Stable matching on a twisted norm fibre for abstract local data

The data are a group `G` with an involutive endomorphism `θ`, a point `p` fixed by `θ` whose
centralizer is commutative, and an embedding `j : H → G` of a group onto the `θ`-fixed points.
The predicate `IsStableFibreMatching` compares the sum of the twisted orbital integrals of a
function on `G` over representatives of the twisted classes of the fibre `{y | y θ(y) = p}` with
the sum of the orbital integrals of a function on `H` over representatives of the conjugacy
classes of the points whose image is conjugate to `p`. The place predicate
`IsPlaceStableFibreMatching` is this predicate for the local data of the Harris division datum at
a place of `ℚ`. For a continuous `θ` on a locally compact second countable Hausdorff group, the
predicate does not depend on the base point of the fibre or on the representatives. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportAbstract {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

/-- Carrying a Haar measure along an equality of subgroups keeps it a Haar measure. -/
local instance instIsHaarMeasureTransportAbstract {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsHaarMeasure] : (transportOrbitSubgroupMeasure h m0).IsHaarMeasure :=
  transportOrbitSubgroupMeasure_isHaarMeasure h m0

section Sets

variable {G : Type*} [Group G] {H : Type*} [Group H]

/-- The twisted norm fibre `{y | y θ(y) = p}`. -/
def twistedNormFibre (θ : G →* G) (p : G) : Set G := {y | y * θ y = p}

/-- The points `u` of `H` whose image `j(u)` is conjugate to `p`. -/
def conjugateStableSet (j : H →* G) (p : G) : Set H := {u | ∃ g : G, j u = g⁻¹ * p * g}

/-- **One twisted centralizer on the fibre.** If `θ` is involutive, fixes `p`, and the elements
commuting with `p` commute with each other, all points of the fibre of `p` have the same twisted
centralizer. -/
theorem twistedCentralizer_eq_of_mem_twistedNormFibre {θ : G →* G} {p : G}
    (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
    (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) {y y₀ : G}
    (hy : y ∈ twistedNormFibre θ p) (hy₀ : y₀ ∈ twistedNormFibre θ p) :
    twistedCentralizer θ y = twistedCentralizer θ y₀ := by
  ext c
  rw [mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy,
    mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy₀]

/-- If `x` and its twisted conjugate `g⁻¹ x θ(g)` both lie in the fibre of `p`, then `g` commutes
with `p`. -/
theorem commute_of_twistedConj_mem_twistedNormFibre {θ : G →* G} {p : G}
    (hθ : ∀ c, θ (θ c) = c) {g x : G} (hx : x ∈ twistedNormFibre θ p)
    (hgx : twistedConj θ g x ∈ twistedNormFibre θ p) : Commute g p := by
  have hx' : x * θ x = p := hx
  have h : g⁻¹ * x * θ g * ((θ g)⁻¹ * θ x * g) = p := by
    have h0 : twistedConj θ g x * θ (twistedConj θ g x) = p := hgx
    simpa only [twistedConj, map_mul, map_inv, hθ] using h0
  have h1 : g⁻¹ * p * g = p := by
    calc g⁻¹ * p * g = g⁻¹ * (x * θ x) * g := by rw [hx']
      _ = g⁻¹ * x * θ g * ((θ g)⁻¹ * θ x * g) := by group
      _ = p := h
  change g * p = p * g
  calc g * p = g * (g⁻¹ * p * g) := by rw [h1]
    _ = p * g := by group

private theorem isTwistedConjugate_symm_abs {θ : G →* G} {x y : G}
    (h : IsTwistedConjugate ⊤ θ x y) : IsTwistedConjugate ⊤ θ y x := by
  obtain ⟨g, -, hg⟩ := h
  refine ⟨g⁻¹, Subgroup.mem_top _, ?_⟩
  rw [← hg, map_inv]
  group

private theorem isTwistedConjugate_trans_abs {θ : G →* G} {x y z : G}
    (h₁ : IsTwistedConjugate ⊤ θ x y) (h₂ : IsTwistedConjugate ⊤ θ y z) :
    IsTwistedConjugate ⊤ θ x z := by
  obtain ⟨g, -, hg⟩ := h₁
  obtain ⟨k, -, hk⟩ := h₂
  refine ⟨g * k, Subgroup.mem_top _, ?_⟩
  rw [← hk, ← hg, map_mul]
  group

/-- **Sums over two systems of representatives.** If `F` and `F'` take equal values at twisted
conjugate representatives, their sums over two systems of representatives of the twisted classes
of `X` agree. -/
theorem sum_eq_sum_of_conjugacyRepresentatives {θ : G →* G} {X : Set G}
    (r r' : ConjugacyRepresentatives θ X) (F : Fin r.count → ℂ) (F' : Fin r'.count → ℂ)
    (hF : ∀ k k', IsTwistedConjugate ⊤ θ (r.rep k : G) (r'.rep k' : G) → F k = F' k') :
    ∑ k, F k = ∑ k', F' k' := by
  classical
  have he : ∀ k, ∃ k', IsTwistedConjugate ⊤ θ (r'.rep k' : G) (r.rep k : G) :=
    fun k => r'.covers (r.rep k)
  have he' : ∀ k', ∃ k, IsTwistedConjugate ⊤ θ (r.rep k : G) (r'.rep k' : G) :=
    fun k' => r.covers (r'.rep k')
  choose e he using he
  choose e' he' using he'
  refine Fintype.sum_equiv
    { toFun := e
      invFun := e'
      left_inv := fun k => r.distinct _ _ (isTwistedConjugate_trans_abs (he' (e k)) (he k))
      right_inv := fun k' => r'.distinct _ _
        (isTwistedConjugate_trans_abs (he (e' k')) (he' k')) } F F' ?_
  intro k
  exact hF k (e k) (isTwistedConjugate_symm_abs (he k))

end Sets

section Matching

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]
  {θ : G →* G} {p : G} {j : H →* G}

/-- **Stable matching on a twisted norm fibre.** Let `θ` be an involutive endomorphism of `G`
fixing `p`, the elements commuting with `p` commuting with each other, and `j : H → G` an
embedding onto the `θ`-fixed points. Let `y₀` be a point of the fibre `{y | y θ(y) = p}`, `rD`
representatives of the twisted classes of the fibre, `rU` representatives of the conjugacy
classes of the points of `H` whose image is conjugate to `p`, with `j(rU.rep l) =
(gU l)⁻¹ p (gU l)`. For measures `mG` on `G` and `mG'` on `H`, the functions `φ` and `f` match
stably if, for every right-invariant Haar measure `mC` on the twisted centralizer of `y₀`, all
quotient measures `ν k` compatible with `mG` and `mC` carried to the (equal) twisted centralizer
of `rD.rep k`, and all quotient measures `ν' l` compatible with `mG'` and the image of `mC` under
the centralizer correspondence `fibreCentralizerConjEquiv` at `rU.rep l`, the sum over `k` of
the twisted orbital integrals of `φ` at `rD.rep k` equals the sum over `l` of the orbital
integrals of `f` at `rU.rep l`. -/
def IsStableFibreMatching (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
    (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) (hj : IsEmbedding j)
    (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u)
    {y₀ : G} (hy₀ : y₀ ∈ twistedNormFibre θ p)
    (rD : ConjugacyRepresentatives θ (twistedNormFibre θ p))
    (rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p))
    (gU : Fin rU.count → G) (hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l)
    (mG : Measure G) (mG' : Measure H) (φ : G → ℂ) (f : H → ℂ) : Prop :=
  ∀ (mC : Measure (twistedCentralizer θ y₀)) [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (ν : ∀ k : Fin rD.count, Measure (LeftQuotient (twistedCentralizer θ (rD.rep k : G))))
    (ν' : ∀ l : Fin rU.count,
      Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) (rU.rep l : H)))),
    (∀ k, IsCompatible _ mG (transportOrbitSubgroupMeasure
      (twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep k).2 hy₀) mC) (ν k)) →
    (∀ l, IsCompatible _ mG'
      (Measure.map (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)) mC) (ν' l)) →
    ∑ k, twistedOrbitalIntegral θ (rD.rep k : G) (ν k) φ =
      ∑ l, twistedOrbitalIntegral (MonoidHom.id H) (rU.rep l : H) (ν' l) f

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- Carrying a measure along two equalities of subgroups is carrying it along their
composite. -/
theorem transportOrbitSubgroupMeasure_trans_abs {K₁ K₂ K₃ : Subgroup G} (h₁ : K₁ = K₂)
    (h₂ : K₂ = K₃) (m : Measure K₃) :
    transportOrbitSubgroupMeasure h₁ (transportOrbitSubgroupMeasure h₂ m) =
      transportOrbitSubgroupMeasure (h₁.trans h₂) m := by
  subst h₁
  subst h₂
  rfl

/-- **Orbital integrals at conjugate points.** If `x = g⁻¹ z g` and `ν_z` is compatible with
`mG'` and a measure `μ_z` on the centralizer of `z`, some quotient measure for the centralizer of
`x` is compatible with `mG'` and the image of `μ_z` under `c ↦ g⁻¹ c g`, and gives the same
orbital integrals at `x` as `ν_z` at `z`. -/
theorem exists_isCompatible_conj_id [MeasurableMul H] {x z : H} (g : H)
    (hx : twistedConj (MonoidHom.id H) g z = x) (mG' : Measure H) [mG'.IsMulLeftInvariant]
    (μz : Measure (twistedCentralizer (MonoidHom.id H) z)) [μz.IsMulRightInvariant]
    (νz : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) z)))
    (hνz : IsCompatible _ mG' μz νz)
    (ψ : twistedCentralizer (MonoidHom.id H) z → twistedCentralizer (MonoidHom.id H) x)
    (hψ : ∀ c, (ψ c : H) = g⁻¹ * c * g)
    (μx : Measure (twistedCentralizer (MonoidHom.id H) x)) [μx.IsMulRightInvariant]
    (hμx : Measure.map ψ μz = μx) :
    ∃ νx : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) x)),
      IsCompatible _ mG' μx νx ∧
      ∀ f : H → ℂ, twistedOrbitalIntegral (MonoidHom.id H) x νx f =
        twistedOrbitalIntegral (MonoidHom.id H) z νz f := by
  subst hx
  have hψ' : ψ = twistedCentralizerConj (MonoidHom.id H) g z :=
    funext fun c => Subtype.ext (hψ c)
  subst hψ' hμx
  exact ⟨_, isCompatible_twistedQuotientConj (MonoidHom.id H) g z μz mG' νz hνz,
    fun f => twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id H) g z νz f⟩

/-- Compatibility only depends on the subgroup measure, not on its invariance instance. -/
theorem isCompatible_of_measure_eq {K : Subgroup G} {mG : Measure G} {m₁ m₂ : Measure K}
    [m₁.IsMulRightInvariant] [m₂.IsMulRightInvariant] {ν : Measure (LeftQuotient K)}
    (h : m₁ = m₂) (hc : IsCompatible K mG m₁ ν) : IsCompatible K mG m₂ ν := by
  subst h
  exact hc

omit [IsTopologicalGroup G] [BorelSpace G] in
private theorem isTwistedConjugate_of_twistedConj_eq {θ : G →* G} {g x y : G}
    (h : twistedConj θ g x = y) : IsTwistedConjugate ⊤ θ x y :=
  ⟨g, Subgroup.mem_top _, h⟩

/-- A Haar measure on a closed subgroup of a locally compact second countable Hausdorff group is
regular. -/
theorem regular_of_isClosed_subgroup [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {K : Subgroup G} (hK : IsClosed (K : Set G)) (m : Measure K)
    [m.IsHaarMeasure] : m.Regular := by
  let _ : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m

/-- **Independence of the base point and of the representatives.** Stable matching for one base
point of the fibre and one choice of representatives gives stable matching for every base point
and every choice of representatives, provided `θ` is continuous and `G` is a locally compact
second countable Hausdorff group. -/
theorem IsStableFibreMatching.of_representatives [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableMul H] (hθc : Continuous θ)
    {hθ : ∀ c, θ (θ c) = c} {hp : θ p = p}
    {hC : ∀ c d : G, Commute c p → Commute d p → Commute c d} {hj : IsEmbedding j}
    {hrange : ∀ c, θ c = c → ∃ u, j u = c} {hjθ : ∀ u, θ (j u) = j u}
    {y₀ : G} {hy₀ : y₀ ∈ twistedNormFibre θ p}
    {rD : ConjugacyRepresentatives θ (twistedNormFibre θ p)}
    {rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)}
    {gU : Fin rU.count → G} {hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l}
    {mG : Measure G} [mG.IsMulLeftInvariant] {mG' : Measure H} [mG'.IsMulLeftInvariant]
    {φ : G → ℂ} {f : H → ℂ}
    (h : IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU mG mG' φ f)
    {y₁ : G} (hy₁ : y₁ ∈ twistedNormFibre θ p)
    (rD' : ConjugacyRepresentatives θ (twistedNormFibre θ p))
    (rU' : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p))
    (gU' : Fin rU'.count → G) (hgU' : ∀ l, j (rU'.rep l : H) = (gU' l)⁻¹ * p * gU' l) :
    IsStableFibreMatching hθ hp hC hj hrange hjθ hy₁ rD' rU' gU' hgU' mG mG' φ f := by
  classical
  intro mC' _ _ ν' ν'' hν' hν''
  have hZ := twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC hy₀ hy₁
  have hreg' : mC'.Regular := regular_of_isClosed_subgroup (isClosed_twistedCentralizer θ hθc y₁) mC'
  -- the division side
  have hD : ∀ k : Fin rD.count, ∃ k' : Fin rD'.count, ∃ g : G,
      twistedConj θ g (rD'.rep k' : G) = rD.rep k := by
    intro k
    obtain ⟨k', g, -, hg⟩ := rD'.covers (rD.rep k)
    exact ⟨k', g, hg⟩
  choose eD gD hgD using hD
  have hZD : ∀ k, twistedCentralizer θ (rD.rep k : G) =
      twistedCentralizer θ (rD'.rep (eD k) : G) := fun k =>
    twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep k).2 (rD'.rep (eD k)).2
  have hZD' : ∀ k', twistedCentralizer θ (rD'.rep k' : G) = twistedCentralizer θ y₁ := fun k' =>
    twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD'.rep k').2 hy₁
  let ν : ∀ k : Fin rD.count, Measure (LeftQuotient (twistedCentralizer θ (rD.rep k : G))) :=
    fun k => transportOrbitQuotientMeasure (hZD k) (ν' (eD k))
  have hν0 : ∀ k, IsCompatible _ mG (transportOrbitSubgroupMeasure (hZD k)
      (transportOrbitSubgroupMeasure (hZD' (eD k)) mC')) (ν k) := fun k =>
    isCompatible_transportOrbitMeasures (hZD k) mG _ (ν' (eD k)) (hν' (eD k))
  have hνc : ∀ k, IsCompatible _ mG (transportOrbitSubgroupMeasure
      (twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep k).2 hy₀)
      (transportOrbitSubgroupMeasure hZ mC')) (ν k) := by
    intro k
    refine isCompatible_of_measure_eq ?_ (hν0 k)
    rw [transportOrbitSubgroupMeasure_trans_abs]
    exact (transportOrbitSubgroupMeasure_trans_abs _ _ _).symm
  have hTD : ∀ k, twistedOrbitalIntegral θ (rD.rep k : G) (ν k) φ =
      twistedOrbitalIntegral θ (rD'.rep (eD k) : G) (ν' (eD k)) φ := by
    intro k
    have hgp : Commute (gD k) p := commute_of_twistedConj_mem_twistedNormFibre hθ
      (rD'.rep (eD k)).2 (by rw [hgD k]; exact (rD.rep k).2)
    have hcomm : ∀ c ∈ twistedCentralizer θ (rD'.rep (eD k) : G), (gD k)⁻¹ * c * gD k = c := by
      intro c hc
      have hcp := ((mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC
        (rD'.rep (eD k)).2 c).1 hc).2
      have hgc : gD k * c = c * gD k := hC _ _ hgp hcp
      rw [mul_assoc, ← hgc]
      group
    let _ : (transportOrbitSubgroupMeasure (hZD' (eD k)) mC').Regular :=
      transportOrbitSubgroupMeasure_regular (hZD' (eD k)) mC'
    exact twistedOrbitalIntegral_eq_of_twistedConj_eq θ (hgD k) (hZD k) hcomm
      (isClosed_twistedCentralizer θ hθc _) mG
      (transportOrbitSubgroupMeasure (hZD' (eD k)) mC') (ν' (eD k)) (hν' (eD k)) _ rfl
      (ν k) (hν0 k) φ
  -- the unitary side
  have hU : ∀ l : Fin rU.count, ∃ l' : Fin rU'.count, ∃ u : H,
      twistedConj (MonoidHom.id H) u (rU'.rep l' : H) = rU.rep l := by
    intro l
    obtain ⟨l', u, -, hu⟩ := rU'.covers (rU.rep l)
    exact ⟨l', u, hu⟩
  choose eU gH hgH using hU
  have hψmem : ∀ l (c : twistedCentralizer (MonoidHom.id H) (rU'.rep (eU l) : H)),
      (gH l)⁻¹ * (c : H) * gH l ∈ twistedCentralizer (MonoidHom.id H) (rU.rep l : H) := by
    intro l c
    rw [← hgH l]
    exact (conj_mem_twistedCentralizer_iff (MonoidHom.id H) (gH l) _ c).2 c.2
  let ψ : ∀ l, twistedCentralizer (MonoidHom.id H) (rU'.rep (eU l) : H) →
      twistedCentralizer (MonoidHom.id H) (rU.rep l : H) :=
    fun l c => ⟨(gH l)⁻¹ * (c : H) * gH l, hψmem l c⟩
  have hψc : ∀ l, Continuous (ψ l) := fun l =>
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hmap : ∀ l, Measure.map (ψ l) (Measure.map (fibreCentralizerConjEquiv hθ hp hC hy₁ hj
      hrange hjθ (hgU' (eU l))) mC') = Measure.map (fibreCentralizerConjEquiv hθ hp hC hy₀ hj
      hrange hjθ (hgU l)) (transportOrbitSubgroupMeasure hZ mC') := by
    intro l
    have hE₁ : Measurable (fibreCentralizerConjEquiv hθ hp hC hy₁ hj hrange hjθ
        (hgU' (eU l))) :=
      (fibreCentralizerConjEquiv hθ hp hC hy₁ hj hrange hjθ (hgU' (eU l))).continuous.measurable
    have hE₀ : Measurable (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)) :=
      (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)).continuous.measurable
    rw [transportOrbitSubgroupMeasure_eq_map, Measure.map_map (hψc l).measurable hE₁,
      Measure.map_map hE₀ (continuous_subtype_val.subtype_mk _).measurable]
    congr 1
    funext c
    apply Subtype.ext
    apply hj.injective
    have hcp : Commute (c : G) p :=
      ((mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy₁ c).1 c.2).2
    have hw : Commute (gU' (eU l) * j (gH l) * (gU l)⁻¹) p := by
      have h1 := hgU l
      rw [← hgH l] at h1
      change j ((gH l)⁻¹ * (rU'.rep (eU l) : H) * gH l) = _ at h1
      rw [map_mul, map_mul, map_inv, hgU' (eU l)] at h1
      change _ * p = p * _
      have h2 : p = (gU' (eU l) * j (gH l) * (gU l)⁻¹)⁻¹ * p *
          (gU' (eU l) * j (gH l) * (gU l)⁻¹) := by
        calc p = gU l * ((gU l)⁻¹ * p * gU l) * (gU l)⁻¹ := by group
          _ = gU l * ((j (gH l))⁻¹ * ((gU' (eU l))⁻¹ * p * gU' (eU l)) * j (gH l)) *
              (gU l)⁻¹ := by rw [h1]
          _ = _ := by group
      calc gU' (eU l) * j (gH l) * (gU l)⁻¹ * p
          = gU' (eU l) * j (gH l) * (gU l)⁻¹ * ((gU' (eU l) * j (gH l) * (gU l)⁻¹)⁻¹ * p *
            (gU' (eU l) * j (gH l) * (gU l)⁻¹)) := by rw [← h2]
        _ = p * (gU' (eU l) * j (gH l) * (gU l)⁻¹) := by group
    have hwc : (gU' (eU l) * j (gH l) * (gU l)⁻¹) * (c : G) =
        (c : G) * (gU' (eU l) * j (gH l) * (gU l)⁻¹) := hC _ _ hw hcp
    change j ((gH l)⁻¹ * (fibreCentralizerConjEquiv hθ hp hC hy₁ hj hrange hjθ
      (hgU' (eU l)) c : H) * gH l) = j (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ
      (hgU l) ⟨(c : G), _⟩ : H)
    rw [map_mul, map_mul, map_inv, fibreCentralizerConjEquiv_apply,
      fibreCentralizerConjEquiv_apply]
    calc (j (gH l))⁻¹ * ((gU' (eU l))⁻¹ * (c : G) * gU' (eU l)) * j (gH l)
        = (j (gH l))⁻¹ * (gU' (eU l))⁻¹ *
          ((c : G) * (gU' (eU l) * j (gH l) * (gU l)⁻¹)) * gU l := by group
      _ = (j (gH l))⁻¹ * (gU' (eU l))⁻¹ *
          ((gU' (eU l) * j (gH l) * (gU l)⁻¹) * (c : G)) * gU l := by rw [hwc]
      _ = (gU l)⁻¹ * (c : G) * gU l := by group
  have hUx : ∀ l, ∃ νx : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H)
      (rU.rep l : H))), IsCompatible _ mG' (Measure.map (fibreCentralizerConjEquiv hθ hp hC hy₀
        hj hrange hjθ (hgU l)) (transportOrbitSubgroupMeasure hZ mC')) νx ∧
      ∀ f : H → ℂ, twistedOrbitalIntegral (MonoidHom.id H) (rU.rep l : H) νx f =
        twistedOrbitalIntegral (MonoidHom.id H) (rU'.rep (eU l) : H) (ν'' (eU l)) f := fun l =>
    exists_isCompatible_conj_id (gH l) (hgH l) mG' _ (ν'' (eU l)) (hν'' (eU l)) (ψ l)
      (fun _ => rfl) _ (hmap l)
  choose νx hνx hTU using hUx
  have hmain := h (transportOrbitSubgroupMeasure hZ mC') ν νx hνc hνx
  calc ∑ k', twistedOrbitalIntegral θ (rD'.rep k' : G) (ν' k') φ
      = ∑ k, twistedOrbitalIntegral θ (rD.rep k : G) (ν k) φ := by
        refine (sum_eq_sum_of_conjugacyRepresentatives rD rD' _ _ fun k k' hkk' => ?_).symm
        have : eD k = k' := rD'.distinct _ _ (isTwistedConjugate_trans_abs
          (isTwistedConjugate_of_twistedConj_eq (hgD k)) hkk')
        subst this
        exact hTD k
    _ = ∑ l, twistedOrbitalIntegral (MonoidHom.id H) (rU.rep l : H) (νx l) f := hmain
    _ = ∑ l', twistedOrbitalIntegral (MonoidHom.id H) (rU'.rep l' : H) (ν'' l') f := by
        refine sum_eq_sum_of_conjugacyRepresentatives rU rU' _ _ fun l l' hll' => ?_
        have : eU l = l' := rU'.distinct _ _ (isTwistedConjugate_trans_abs
          (isTwistedConjugate_of_twistedConj_eq (hgH l)) hll')
        subst this
        exact hTU l f

end Matching

section Place

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- **The place predicate is the abstract one.** Stable matching on a regular twisted norm fibre
at a place `v` of `ℚ` is stable matching for the local data: the twist `θ_v` of `G_ℚ(ℚ_v)`, the
point `1 ⊗ a`, and the embedding of `G₀(ℚ_v)`. -/
theorem isPlaceStableFibreMatching_iff {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y₀ : PlaceGroupPoints ℚ GQ v}
    (hy₀ : y₀ ∈ placeTwistedFibre D a v)
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v) (placeTwistedFibre D a v))
    (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
      (rU.rep l : PlaceGroupPoints ℚ G₀ v) = (gU l)⁻¹ * divisionRationalLocalPoint D v a * gU l)
    (mG : Measure (PlaceGroupPoints ℚ GQ v)) (mG' : Measure (PlaceGroupPoints ℚ G₀ v))
    (φ : PlaceGroupPoints ℚ GQ v → ℂ) (f : PlaceGroupPoints ℚ G₀ v → ℂ) :
    IsPlaceStableFibreMatching D ha hreg v hy₀ rD rU gU hgU mG mG' φ f ↔
      IsStableFibreMatching (divisionRationalLocalTwist_twist D v)
        (divisionRationalLocalTwist_localPoint D ha v)
        (commute_of_commute_divisionRationalLocalPoint D hreg v)
        ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ v)
          (unitaryDivisionInclusion D)).isEmbedding
        (exists_unitaryDivisionInclusion_eq_of_twist D v)
        (divisionRationalLocalTwist_unitaryDivisionInclusion D v) hy₀ rD rU gU hgU mG mG' φ f :=
  Iff.rfl

end Place

end Langlands.Shimura.HarrisClozel
