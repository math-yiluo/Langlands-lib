import Langlands.Endoscopy.GenericIntertwining.ClassicalApplication
import Langlands.Endoscopy.GenericIntertwining.Translation

/-! # Whittaker comparison after left translation of the source -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped _root_.Topology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D F : Parabolic G} (ε : Conjugator D F) (w : Lift D D)
    {U : Subgroup G} {χ : U →* ℂˣ}

namespace Conjugator

/-- Regard the final functional on the model for the single lift. -/
def target (π : Representation ℂ D.M V)
    (Ω : Whittaker.functionals U χ (D.ind ((ε.residual w).act (ε.toLift.act π)))) :
    Whittaker.functionals U χ (D.ind (w.act π)) :=
  Whittaker.functionalsComap (D.map ((ε.factor w).align π).symm) Ω

theorem target_translate (π : Representation ℂ D.M V)
    (Ω : Whittaker.functionals U χ (D.ind ((ε.residual w).act (ε.toLift.act π))))
    (J : (F.ind (ε.toLift.act π)).IntertwiningMap (D.ind ((ε.residual w).act (ε.toLift.act π))))
    (f : D.sections π) :
    (ε.target w π Ω).val (ε.translate w π J f) = Ω.val (J (ε.left π f)) := by
  apply congrArg Ω.val
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact ((ε.factor w).align π).symm_apply_apply _

variable (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (F.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    {K : Subgroup G} {C r : ℂ → ℂ} {s : ℂ} {S : Set ℂ}
    {Ωε : ∀ z, Whittaker.functionals U χ (F.ind (ε.toLift.act (π z)))}
    {Ω : ∀ z, Whittaker.functionals U χ (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}

/-- Transfer comparison to the original parabolic before specializing.
Both meromorphicity and continuity are tested on translated flat families. -/
theorem comparison (hε : ε.rep ∈ K)
    (h : (ε.residual w).Comparison K (fun z => ε.toLift.act (π z)) J R
      (fun z => (Ωε z).val) Ω C r s S) :
    w.Comparison K π (fun z => ε.translate w (π z) (J z)) (fun z => ε.translate w (π z) (R z))
      (fun z => (Ωε z).val.comp (ε.left (π z)).toIntertwiningMap.toLinearMap)
      (fun z => ε.target w (π z) (Ω z)) C r s S := by
  refine ⟨h.start, ?_, h.meroC, ?_, ?_, ?_⟩
  · filter_upwards [h.coefficient] with z hz f
    rw [target_translate]
    exact hz (ε.left (π z) f)
  · intro f hf
    simp only [target_translate]
    exact h.meroJ _ (ε.flat hε hf)
  · filter_upwards [h.normalization] with z hz f
    change D.map ((ε.factor w).align (π z)) (J z (ε.left (π z) f)) =
      r z • D.map ((ε.factor w).align (π z)) (R z (ε.left (π z) f))
    rw [hz, map_smul]
  · intro f hf
    simp only [target_translate]
    exact h.regular _ (ε.flat hε hf)

end Conjugator

namespace ClassicalTable

variable [MeasurableSpace G] [SecondCountableTopology G]
    {m : ℕ} (T : ClassicalTable m) (d : Direction m) {l : List (Root m)} {σ : SignedPermutation m}
    (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (F.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}

/-- The determinant-minus-one form of the comparison. The ordered reduction is
on the conjugate source. The conclusion is on the original induced model. -/
theorem exceptional (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (x : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ x.K) {s : ℂ} (hs : s ∈ x.S)
    (hr : ∀ᶠ z in 𝓝[≠] s, (ε.residual w).HasReduction (ε.toLift.act (π z)) (J z)
      (x.Ω z) (x.Ωw z) (T.coefficients d l z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : F.sections (ε.toLift.act (π z)),
      J z f = T.normalizer d l z • R z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (x.Ω 0)
      (ε.target w (π 0) (x.Ωw 0)) := by
  have h := ε.comparison w π (Ωε := x.Ω) hε (T.comparison d x hs hr hn)
  exact h.exceptional hε x.source (T.limit d ht hl he)

end ClassicalTable

end Langlands.Endoscopy.GenericIntertwining
