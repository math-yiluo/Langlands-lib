import Langlands.Stabilization.Geometric.Descent.PureLifting
import Langlands.Stabilization.Geometric.Descent.PureTransportSpecialization
import Langlands.Stabilization.Geometric.LocalAlgebraicPointDensityStatement
import Langlands.Stabilization.Geometric.SmoothParameters

/-! # Algebraic local changes and integral levels for pure families -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.MW
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

section Adjusted

variable {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  {A : Component F} {p : Cochain A} {r : Cochain (baseComponent A K)}
  (c : ClosureMap F K) (C : PureChart A p) (M : PureChart (baseComponent A K) r)

/-- A comparison of two components with a global geometric change
of the first chart that matches the two cocycles. -/
structure Adjusted where
  change : barSpec F ⟶ A.sc.X
  matchesLocal : Matches c (adjust p change) r
  loc : ComponentLocalization C.B M.B
  compares : Compares c (adjustChart C change) M loc

theorem Adjusted.of_matches (hC : IsIso C.B.π) (hM : IsIso M.B.π) (h : Matches c p r) :
    ∃ a : Adjusted c C M, a.change = 1 := by
  have hm : Matches c (adjust p 1) r := by
    intro σ
    rw [h, adjust, MonObj.comp_one, inv_one, one_mul, mul_one]
  obtain ⟨l, hl⟩ := exists_comparison c (adjustChart C 1) M hm hC hM
  exact ⟨⟨1, hm, l, hl⟩, rfl⟩

variable {c C M}

theorem Adjusted.compares_original (a : Adjusted c C M) (ha : a.change = 1) :
    Compares c C M a.loc := by
  intro T f x
  rw [a.compares]
  change MulAut.conj (c.test f ≫ A.project a.change) (C.e.toFun (c.test f) (a.loc.forget x)) = _
  rw [ha, Component.project, MonObj.one_comp, MonObj.comp_one, MulAut.conj_apply,
    one_mul, inv_one, mul_one]

end Adjusted

variable {F : Type} [Field F] [NumberField F] {A : Component F} {p q : Cochain A}
  (hd : LocalAlgebraicPointDensityStatement)

namespace Transport

variable (P : Transport p q)

include hd in
theorem dense_lift (v : Place F) (c : ClosureMap F (AtPlace F v))
    (W : Set (RingPoint F P.X (AtPlace F v)))
    (ho : letI := P.affine; IsOpen W) (hw : W.Nonempty) :
    ∃ t ∈ W, Nonempty (Lift c P t) := by
  let := P.affine
  let := P.smooth
  obtain ⟨t, ht, y, hy⟩ := hd F v c P.X W ho hw
  exact ⟨t, ht, ⟨⟨y, Over.OverMorphism.ext hy⟩⟩⟩

include hd in
theorem exists_lift (v : Place F) (c : ClosureMap F (AtPlace F v)) (h : Related c p q) :
    ∃ t : RingPoint F P.X (AtPlace F v), Nonempty (Lift c P t) := by
  let := P.affine
  obtain ⟨x⟩ := point_of_related c P h
  obtain ⟨t, _, ht⟩ := dense_lift hd P v c Set.univ isOpen_univ ⟨x, Set.mem_univ _⟩
  exact ⟨t, ht⟩

local instance valuation (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

include hd in
/-- Choose parameters everywhere at finite places, with the integrality
condition for each regular function separately. -/
theorem finite_lifts (c : ∀ v : FinitePlace F, ClosureMap F (FiniteCompletion F v))
    (h : ∀ v, Related (c v) p q) :
    ∃ t : ∀ v : FinitePlace F, RingPoint F P.X (FiniteCompletion F v),
      (∀ v, Nonempty (Lift (c v) P (t v))) ∧
      letI := P.affine
      ∀ a : Γ(P.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite,
        affineSchemePointEquiv F P.X (FiniteCompletion F v) (t v) a ∈ 𝒪[FiniteCompletion F v] := by
  classical
  let := P.affine
  let := P.smooth
  let := P.connected
  obtain ⟨S, t, ht, hi⟩ := UniformlyIntegralPoints.exists_parameters_of_smooth_connected P.X
    (fun v x => Nonempty (Lift (c v) P x)) (fun v => dense_lift hd P (.inr v) (c v))
  choose u hu using fun v => exists_lift hd P (.inr v) (c v) (h v)
  refine ⟨fun v => if hv : v ∉ S then t v hv else u v, fun v => ?_, fun a => ?_⟩
  · dsimp only
    split
    · exact ht _ _
    · exact hu _
  · filter_upwards [S.eventually_cofinite_notMem, hi a] with v hv ha
    rw [dite_eq_left hv]
    exact ha hv

end Transport

include hd in
theorem exists_adjusted (v : Place F) (c : ClosureMap F (AtPlace F v))
    (C : PureChart A p) (D : PureChart A q) {r : Cochain (At A v)} (M : PureChart (At A v) r)
    (hp : Frame.IsCocycle A p) (hq : Frame.IsCocycle A q)
    (hC : IsIso C.B.π) (hM : IsIso M.B.π) (h : Related c p q) (hr : Matches c q r) :
    Nonempty (Adjusted c C M) := by
  obtain ⟨P⟩ := Transport.nonempty hp hq C D
  obtain ⟨_, ⟨u⟩⟩ := Transport.exists_lift hd P v c h
  have hm := u.matches_adjust hr
  obtain ⟨l, hl⟩ := exists_comparison c (adjustChart C u.change) M hm hC hM
  exact ⟨⟨u.change, hm, l, hl⟩⟩

include hd in
/-- Choose comparisons with the same target as a fixed reference component.
Their levels agree with the reference levels outside a finite set. -/
theorem finite_adjusted (c : ∀ v : FinitePlace F, ClosureMap F (FiniteCompletion F v))
    (C : PureChart A p) (D : PureChart A q)
    {r : ∀ v : FinitePlace F, Cochain (At A (.inr v))}
    (M : ∀ v, PureChart (At A (.inr v)) (r v))
    (hp : Frame.IsCocycle A p) (hq : Frame.IsCocycle A q)
    (hC : IsIso C.B.π) (hM : ∀ v, IsIso (M v).B.π)
    (h : ∀ v, Related (c v) p q) (hr : ∀ v, Matches (c v) q (r v)) :
    ∃ a : ∀ v, Adjusted (c v) C (M v), ∀ᶠ v : FinitePlace F in cofinite,
      ∀ m : ComponentLocalization D.B (M v).B, Compares (c v) D (M v) m →
        (a v).loc.level = m.level := by
  classical
  obtain ⟨P⟩ := Transport.nonempty hp hq C D
  let := P.affine
  obtain ⟨t, ht, hi⟩ := Transport.finite_lifts hd P c h
  let u := fun v => Classical.choice (ht v)
  have hm := fun v => (u v).matches_adjust (hr v)
  choose l hl using fun v => exists_comparison (c v) (adjustChart C (u v).change) (M v)
    (hm v) hC (hM v)
  refine ⟨fun v => ⟨(u v).change, hm v, l v, hl v⟩, ?_⟩
  have he := ComponentLocalization.eventually_level_eq_of_family C.B D.B (P.map C D)
    (P.symm.map D C) (S := Set.univ) (fun v _ => t v) (fun a => (hi a).mono fun _ h _ => h)
  filter_upwards [he] with v hv m hm'
  exact hv (Set.mem_univ _) (l v) m ((u v).map_coefficient C D (M v) (hl v) hm')
    ((u v).symm_map_coefficient C D (M v) (hl v) hm')

end Langlands.Stabilization.Geometric.Descent.PureFamily
