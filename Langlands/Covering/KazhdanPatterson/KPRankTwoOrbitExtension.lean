import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
open Set
open scoped CompactlySupported
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.TraceFormula _root_.Topology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H]
local notation "Z" => twistedCentralizer (MonoidHom.id H)
local notation "orb" => twistedOrbitFunction (MonoidHom.id H)

private theorem exists_extension {Q : Type*} [TopologicalSpace Q] {e : Q → H}
    (he : IsClosedEmbedding e) {f : Q → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ u : C_c(H, ℂ), ∀ z, u (e z) = f z := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' he (⟨f,hf⟩ : C(Q, ℂ))
  obtain ⟨k,hk,_,hc,_⟩ := exists_continuous_one_zero_of_isCompact (hs.image he.continuous)
    isClosed_empty (disjoint_empty _)
  refine ⟨⟨⟨fun x => k x • g x, k.continuous.smul g.continuous⟩,hc.smul_right⟩,fun z => ?_⟩
  change k (e z) • g (e z) = f z
  rw [show g (e z) = f z from congrFun hg z]
  by_cases hz : f z = 0
  · rw [hz,smul_zero]
  · rw [show k (e z) = 1 from hk ⟨z,subset_tsupport f hz,rfl⟩,one_smul]

/-- A compactly supported test on a group whose restriction to a specified closed
conjugacy class has been prescribed on its centralizer quotient. -/
def closedOrbitExtension (x : H) (hx : IsClosed (Set.range fun y : H => y⁻¹ * x * y))
    (f : LeftQuotient (Z x) → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) : C_c(H, ℂ) :=
  (exists_extension (isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id H) continuous_id x hx)
    hf hs).choose

theorem closedOrbitExtension_spec (x : H) (hx : IsClosed (Set.range fun y : H => y⁻¹ * x * y))
    (f : LeftQuotient (Z x) → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    orb x (closedOrbitExtension x hx f hf hs) = f := by
  funext z
  obtain ⟨y,rfl⟩ := Quotient.exists_rep z
  exact (exists_extension (isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id H)
    continuous_id x hx) hf hs).choose_spec (leftQuotientMap (Z x) y)

/-- A covering test on a lift of `b` descends to a compactly supported function
whenever its values factor through the ordinary centralizer quotient and the orbit is closed. -/
theorem projectedOrbit_compact {p : G →* H} (hp : IsOpenQuotientMap p) (a : G) (b : H)
    (ha : p a = b) (hb : IsClosed (Set.range fun y : H => y⁻¹ * b * y))
    (S : Subgroup H) (hS : S = Z b) (u : C_c(G, ℂ)) {f : LeftQuotient S → ℂ}
    (hf : ∀ g, f (leftQuotientMap S (p g)) = u (g⁻¹ * a * g)) :
    Continuous f ∧ HasCompactSupport f := by
  subst S
  have he := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id H) continuous_id b hb
  let : T2Space (LeftQuotient (Z b)) := he.isEmbedding.t2Space
  constructor
  · rw [(leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff,
      hp.isQuotientMap.continuous_iff]
    simp only [Function.comp_def,hf]
    exact u.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  · apply HasCompactSupport.of_support_subset_isCompact
      (he.isCompact_preimage (u.hasCompactSupport.image hp.continuous))
    intro z
    obtain ⟨y,rfl⟩ := Quotient.exists_rep z
    obtain ⟨g,rfl⟩ := hp.surjective y
    intro hz
    refine ⟨g⁻¹ * a * g,subset_tsupport u (fun h => hz ((hf g).trans h)),?_⟩
    change p (g⁻¹ * a * g) = (p g)⁻¹ * b * p g
    rw [map_mul,map_mul,map_inv,ha]

end Langlands.KazhdanPatterson.RankTwoMoments
