import Langlands.Covering.KazhdanPatterson.KPLeviArchOccurrence
import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientProduct
import Langlands.Covering.KazhdanPatterson.KPLeviInfinitePower
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.Global.AdelicGroupPointTopology

/-! # Cyclic coefficients on determinant powers from the finite part -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global GroupScheme _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction

variable {M E H J : Type} [Group M] [Group H] [Group J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K : Type} [Field K] [NumberField K] {r : ℕ}

/-- A nonzero vector for the second factor suffices when the first one is
an infinite adelic general linear group acting continuously. -/
theorem HasFiniteCyclicCoefficients.exists_of_infinite_product [CompleteSpace E]
    [Nontrivial E] {ρ : Representation ℂ M E}
    (hn : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ) (j : H →* M)
    (hj : IsCentralizerFactor j) (f : InfiniteAdelicGL K r →* H) (g : J →* H)
    (hs : ∀ x, ∃ a b, x = f a * g b) (hc : ∀ a b, Commute (f a) (g b))
    (hf : ∀ x, Continuous fun a => ρ (j (f a)) x)
    (hg : ∃ x, x ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j.comp g)) x) :
    ∃ y, y ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp j) y := by
  let e := GeneralLinearGroupPoints.infiniteHomeomorph K r
  let u := f.comp e.toMonoidHom
  have hs' (x : H) : ∃ a b, x = u a * g b := by
    obtain ⟨a,b,h⟩ := hs x
    obtain ⟨a,rfl⟩ := e.surjective a
    exact ⟨a,b,h⟩
  have hu : IsCentralizerFactor (j.comp u) := hj.comp (by
    intro x
    obtain ⟨a,b,rfl⟩ := hs' x
    exact ⟨g b,fun s => (hc (e s) b).symm,a,(hc (e a) b).eq⟩)
  have hG := isConnectedReductive_generalLinear K (Fin r)
  have : LocallyOfFiniteType (kpLinearScheme K r).X.hom := by
    have := hG.smooth
    infer_instance
  have h := IsCentralizerFactor.infinite_occurrence K (kpLinearScheme K r) hG hn hi
    (j.comp u) hu (fun x => (hf x).comp e.continuous)
  exact exists_of_product hn hi j hj u g hs' (fun a b => hc (e a) b)
    (h.exists_finite fun a => hn _) hg

namespace KPTraceCoverData
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)

/-- The cyclic coefficient condition restricted to the kernel of the infinite projection. -/
def HasFinitePartCoefficients (ρ : Representation ℂ M E) (j : C.idelePower →* M) : Prop :=
  ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j.comp C.finiteIdelePower.subtype)) v

/-- The archimedean factor of a block of size at least two requires no
additional coefficient hypothesis. -/
theorem exists_finite_of_finitePart [CompleteSpace E] [Nontrivial E] (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c) {ρ : Representation ℂ M E}
    (hn : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ)
    (j : C.idelePower →* M) (hj : IsCentralizerFactor j)
    (hc : letI := C.topology
          letI := C.datum.adelicTopology
          ∀ x, Continuous fun g => ρ (j g) x)
    (hf : C.HasFinitePartCoefficients ρ j) :
    ∃ y, y ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp j) y := by
  let := C.topology
  let := C.datum.adelicTopology
  exact HasFiniteCyclicCoefficients.exists_of_infinite_product hn hi j hj
    (C.infinitePowerLift hr h1) C.finiteIdelePower.subtype (C.split_idelePower hr h1)
    (C.infinitePowerLift_commute hr h1) (fun x => (hc x).comp
      (C.continuous_infinitePowerLift hr h1)) hf

end KPTraceCoverData
end Langlands.KazhdanPatterson
