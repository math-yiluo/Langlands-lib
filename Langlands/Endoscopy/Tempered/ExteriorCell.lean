import Langlands.Endoscopy.Tempered.ExteriorCellStatement
import Langlands.Endoscopy.Tempered.CommonCell

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal JacquetTest MeasureTheory
open scoped Classical

universe u v w i g r o a j t q f k

namespace ExteriorEquations
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G} {P Q : Parabolic G}
    {τ : Representation ℂ P.M V} {C C' : JacquetCell U} {ω : Module.Dual ℂ V}

/-- Transport a local Jacquet evaluation back to the original cell by
left translation followed on the argument by the exterior group action. -/
private theorem transport (ε : Conjugator P Q) (q : C.domain ≃ₜ* C'.domain)
    (hχ : Outer.Preserves ε.rep U χ) (hl : C'.long = ε.rep * C.long * ε.rep⁻¹)
    (hq : ∀ n, (q n : G) = ε.rep * (n : G) * ε.rep⁻¹) (hm : MeasurePreserving q C.μ C'.μ)
    (Λ : functionals U χ (Q.ind (ε.toLift.act τ)))
    (hΛ : JacquetValue C' χ Q (ε.toLift.act τ) ω Λ) :
    ∃ K : Subgroup G, C.long ∈ K ∧ IsOpen (K : Set G) ∧ Values C χ P τ ω
      (Outer.pullback hχ (P.ind τ) (functionalsComap (ε.left τ).toIntertwiningMap Λ)) K := by
  obtain ⟨K, hlK, ho, -, -, hv⟩ := values_of_continuation hΛ
  let c := (MulAut.conj ε.rep).toMonoidHom
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨K.comap c, ?_, ho.preimage hc, ?_⟩
  · change ε.rep * C.long * ε.rep⁻¹ ∈ K
    exact hl ▸ hlK
  intro N v f hN hfin hK hchar heval
  let N' : Set C'.domain := q.symm ⁻¹' N
  have hmeas' : MeasurableSet N' := hN.preimage q.symm.continuous.measurable
  have hmem (n : C.domain) : q n ∈ N' ↔ n ∈ N := by simp [N']
  have hvol : C'.μ N' = C.μ N := by
    rw [← hm.map_eq, Measure.map_apply hm.measurable hmeas']
    exact congrArg C.μ (Set.ext hmem)
  change Λ.val (ε.left τ (P.ind τ ε.rep f)) = _
  rw [Measure.real, ← hvol]
  refine hv N' v _ hmeas' (hvol ▸ hfin) ?_ ?_ ?_
  · intro m h
    obtain ⟨n,rfl⟩ := q.surjective m
    have he : C'.long⁻¹ * (q n : G) = c (C.long⁻¹ * (n : G)) := by
      rw [map_mul, map_inv, hl, hq]
      rfl
    rw [he]
    exact hK n ((hmem n).mp h)
  · intro m h
    obtain ⟨n,rfl⟩ := q.surjective m
    obtain ⟨u, hu, he⟩ := hχ (Subgroup.inclusion C.le n)
    have eq : Subgroup.inclusion C'.le (q n) = u := by
      apply Subtype.ext
      exact (hq n).trans (eq_mul_inv_iff_mul_eq.mpr hu.symm).symm
    rw [eq, he, hchar n ((hmem n).mp h)]
  · intro m
    obtain ⟨n,rfl⟩ := q.surjective m
    have eq : ε.rep⁻¹ * (C'.long⁻¹ * (q n : G)) = C.long⁻¹ * (n : G) * ε.rep⁻¹ := by
      rw [hl, hq]
      group
    rw [Conjugator.left_eval, eq]
    change P.eval τ f (C.long⁻¹ * (n : G) * ε.rep⁻¹ * ε.rep) = _
    rw [inv_mul_cancel_right, heval, hmem]

set_option maxHeartbeats 1000000 in
/-- The exceptional equation on the full space of functionals allows
any finite multiplicity on the common cell. -/
theorem fixes {u : Lift P P} {T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))}
    {L : Submodule ℂ (Module.Dual ℂ V)} [FiniteDimensional ℂ L]
    (h : ExteriorEquations H U χ δ P u τ T L) (hχ : Outer.Preserves δ U χ)
    (e : functionals U χ (P.ind τ) ≃ₗ[ℂ] L)
    (E : (u.act τ).Equiv τ) (hw : ∀ ω : L, ω.val.comp E.toLinearMap = ω.val)
    (ℓ : functionals U χ (P.ind τ)) (x) :
    ℓ.val (u.selfMap τ T E (P.ind τ δ x)) = ℓ.val x := by
  obtain ⟨-, hs, hp, Q, ε, C, C', q, rfl, -, hl, hq, hm, hd, hc, hk, hω⟩ := h
  refine CellEquations.fixes_after (C := C) (T := T) (P.ind τ ε.rep)
    (fun m => ⟨Outer.pullback hχ (P.ind τ) m, fun _ => rfl⟩) hs hp hd hc hk ?_ e E hw ℓ x
  intro ω hn
  obtain ⟨Λ, Λ', hΛ, hΛ', he⟩ := hω ω hn
  exact ⟨_, Λ, transport ε q hχ hl hq hm Λ' hΛ', hΛ,
    fun y => LinearMap.congr_fun he (P.ind τ ε.rep y)⟩

end ExteriorEquations

set_option maxHeartbeats 2500000 in
/-- On a single full cell each residual occurrence contributes its
entire Whittaker space, including when that space has dimension two. -/
theorem TablePlace.SignedSource.inducedRank
    {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})
    {U : Subgroup (P.B.group P.x).X} {χ : U →* ℂˣ}
    (cells : Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀)
      (character S.α S.ξ))
    (hs : ∀ b, IsSmooth ((P.inducingAt b).comp (model P).project))
    (fin : ∀ b, FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b)))
    (b : P.residualOcc) :
    Module.finrank ℂ (functionals U χ
      (P.R.ind P.p ((P.B.packet P.p.residual).toSupport b))) =
      Module.finrank ℂ (functionals S.N₀ S.ξ (residualPart P b)) := by
  obtain ⟨_, _, _, dim⟩ := signedBlockLines P.p P.R.linear S.proper S.θ S.sources S.N S.ψ S.coords
  have hd := dim S.A S.α S.axis S.projects
  obtain ⟨_, e⟩ := S.fullHeredity cells hs fin ((P.B.packet P.p.residual).toSupport b)
  exact e.some.finrank_eq.trans (slice (β := S.ξ) (residualPart P b) hd).some.finrank_eq

set_option maxHeartbeats 6500000 in
/-- The exceptional equations on a common full cell give the exterior
action on every induced Whittaker space, and the residual count two
passes to the full inductions. -/
theorem exteriorCell : ExteriorCellStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k} := by
  intro P _ S h
  obtain ⟨kind, out, split, δ, U, χ, hδ, hsq, -, hχ, det, unique, cells, hs, fin, count, h⟩ := h
  refine ⟨kind, out, split, δ, U, χ, hδ, hsq, det, unique, ?_, ?_⟩
  · intro c ℓ y
    obtain ⟨hfin,e⟩ := S.fullHeredity cells hs fin c
    by_cases hn : Nontrivial (functionals U χ (P.R.ind P.p c))
    case neg =>
      have := not_nontrivial_iff_subsingleton.mp hn
      rw [Subsingleton.elim ℓ 0]
      rfl
    obtain ⟨Z, u, hu, hc⟩ := h c (e.some.toEquiv.nontrivial_congr.mp hn)
    obtain ⟨E, hE, hS⟩ := shiftedRealization P.R P.p P.z S.ε S.shift_sq c Z u hu
    let π := P.R.linear.inducing P.p c
    let F := (modelFunctionals Z.model U χ π).trans e.some
    let L := functionalsComap (Z.model.fromD (Z.model.rep_levi π)) ℓ
    let t := Z.model.toD (Z.model.rep_levi π)
    refine (congrArg L.val (hS (P.R.ind P.p c δ y)).symm).trans ?_
    refine (congrArg (fun v => L.val (u.selfMap (Z.model.rep π)
      (u.normalizedOperator _ (Z.family _) (Z.scalar P.z.toWeyl)) E v))
      (Representation.IntertwiningMap.isIntertwining _ _ t δ y)).trans ?_
    refine ExteriorEquations.fixes hc hχ F E ?_ L (t y)
    intro ω
    rw [hE]
    exact S.shiftedFix c ω
  · refine Eq.trans ?_ count
    exact Finset.sum_congr rfl fun b _ => S.inducedRank cells hs fin b

end Langlands.Endoscopy.Tempered
