import Langlands.Stabilization.Descent.UnitaryCoefficient
import Langlands.Stabilization.Descent.ParameterClassesProof
import Langlands.Stabilization.TwistedElliptic.EllipticClassesProof

/-! # The ordinary identity class in the unitary coefficient sums -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global TwistedElliptic TwistedElliptic.EllipticClasses PrenormParameters
open StableCorrespondence StableParameters GeometricCoefficients Endoscopy.SimultaneousTransfer
open UnitaryOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace UnitaryOrbit.Alignment

variable {C : Chart} {F : Diagonal C} {M : Model F.A C.D}
  {B : PrenormParameters.Comparison M} {V : Finset (Place ℚ)} {A : Input ℚ V}
  {J : ClassComparison C.hG B} {D : A.Parameters} (T : Alignment J D)

/-- Changing the presentation of the space preserves rational conjugacy. -/
private theorem cast_conj {S U : Space ℚ} (h : S = U) (a b : S.Point) :
    (∃ g, (rationalTwist U.twist).conj g (cast (congrArg Space.Point h) a).val =
      (cast (congrArg Space.Point h) b).val) ↔
    ∃ g, (rationalTwist S.twist).conj g a.val = b.val := by
  cases h
  rfl

private theorem globalOrbit_eq (a b : A.Point) :
    A.globalOrbit a = A.globalOrbit b ↔ b ∈ A.globalOrbit a := by
  have mem (u v : A.Point) : v ∈ A.globalOrbit u ↔
      (rationalTwist A.X.twist).IsConjugate ⊤ u.val v.val := by
    simp [Input.globalOrbit, Endoscopy.TwistedSpace.IsConjugate]
  have e := conj_equivalence A.X.twist
  constructor
  · intro h
    rw [h, mem]
    exact e.refl b.val
  · intro h
    have hab := (mem a b).mp h
    ext z
    rw [mem, mem]
    exact ⟨fun hz => e.trans (e.symm hab) hz, fun hz => e.trans hab hz⟩

private theorem ordinary_eq (r : MW.Semisimple C.θ) :
    T.ordinary r = T.ordinary (unitaryPoint C) ↔
      ∃ g, (rationalTwist C.θ).conj g 1 = r.val := by
  rw [eq_comm, Subtype.ext_iff, ordinary, ordinary]
  dsimp only
  rw [globalOrbit_eq]
  refine (cast_conj T.same (J.point (unitaryPoint C)) (J.point r)).trans ?_
  rw [J.point_val, J.point_val]
  rfl

private theorem ordinary_surjective : Function.Surjective T.ordinary := by
  rintro ⟨_, a, rfl⟩
  obtain ⟨b, hb⟩ := (Equiv.cast (congrArg Space.Point T.same)).surjective a
  obtain ⟨r, rfl⟩ := J.point.surjective b
  exact ⟨r, Subtype.ext (congrArg A.globalOrbit hb)⟩

/-- Compare the label of each rational orbit to the positive readout at `1`. -/
private theorem label_iff {x : Geom C.L.group} {p : MW.Parameter F.A C.D}
    (hp : F.realizes x p) (r : MW.Semisimple C.θ) :
    D.label (T.ordinary r) = T.parameter p ↔ StablyConjugate C.hG C.θ 1 r.val := by
  let a := cast (congrArg Space.Point T.same) (J.point r)
  have ha : D.stableClass (T.ordinary r) = orbitClass a := Subtype.ext (D.stableClass_eq a)
  rw [Input.Parameters.label, ha, T.chi (J.point r), parameter,
    ← J.compute (unitaryPoint C) x p hp.1]
  refine (Equiv.cast (congrArg Stab T.source)).injective.eq_iff.trans ?_
  rw [J.chiDesc.injective.eq_iff, eq_comm, orbitClass_eq_iff, J.point_val, J.point_val]
  rfl

/-- The fixed coset of an actual transporter gives a rational semisimple endpoint. -/
private theorem rational_endpoint (y : C.inclusion.Y) :
    ∃ r : MW.Semisimple C.θ, endpoint C.θ 1 y.val = geometricPoint r.val := by
  have : IsAffineHom C.G.X.hom := C.hG.isAffineHom
  have : Smooth C.G.X.hom := C.hG.smooth
  have hy : IsStableTransporter C.hG C.θ 1 y.val := y.property
  let c : FixedCosets C.hG C.θ 1 := ⟨Quotient.mk _ y.val, fun _ h =>
    change_rep C.hG hy (QuotientGroup.rightRel_apply.mp (Quotient.exact h.symm))⟩
  obtain ⟨f, -, hf, -⟩ := ((stableConjugacy C.hG C.θ).2 1).1
  have he := (hf c y.val rfl).symm
  exact ⟨⟨(f c).val, EllipticTransport.quasiSemisimple C.θ he C.ss⟩, he⟩

/-- Recover the ordinary class from the endpoint, independently of the witness. -/
private theorem mem_fibre_iff (y : C.inclusion.Y) {r : MW.Semisimple C.θ}
    (hr : endpoint C.θ 1 y.val = geometricPoint r.val) (O : A.GlobalClass) :
    y ∈ T.fibre O ↔ T.ordinary r = O := by
  have : IsAffineHom C.G.X.hom := C.hG.isAffineHom
  constructor
  · rintro ⟨s, hs, h⟩
    have hrs : r = s := Subtype.ext (geo_injective (hr.symm.trans hs))
    exact (congrArg T.ordinary hrs).trans h
  · exact fun h => ⟨r, hr, h⟩

end UnitaryOrbit.Alignment

/-- A realized parameter has finite coefficient support, by the finitely many
local rational classes inside the stable class of its realization. -/
private theorem realized_sums {V : Finset (Place ℚ)} {A : Input ℚ V}
    {D : A.Parameters} (h : D.RationalLocalization) {X : D.Param}
    {O₁ : A.GlobalClass} (h₁ : D.label O₁ = X) :
    SumsOn {O | D.label O = X} D.coeff (D.invariant X) := by
  obtain ⟨a, ha⟩ := (D.atV O₁).property
  let Q : A.Class := fun v =>
    ⟨(atCompletion A.X.space v).orbit (a v), Set.mem_range_self (a v)⟩
  have hQ : (D.atV O₁).val ∈ rationalClasses Q :=
    ⟨a, fun v => (stableConjugacy (atCompletion A.X.space v).reductive
      (atCompletion A.X.space v).twist).1.refl (a v).val, ha⟩
  have hX : X ∈ D.fibre Q := h₁ ▸ (h.2 O₁ Q).mp hQ
  have hc : {c : A.LocalClass | c.val ∈ rationalClasses Q}.Finite :=
    (A.finite Q).preimage Subtype.val_injective.injOn
  refine ⟨(hc.biUnion fun c _ => (h.1 c).1).subset ?_, rfl⟩
  rintro O ⟨(hO : D.label O = X), hn⟩
  have hm : D.atV O ∈ {c : A.LocalClass | c.val ∈ rationalClasses Q} :=
    (h.2 O Q).mpr (hO.symm ▸ hX)
  exact Set.mem_biUnion hm ⟨rfl, hn⟩

/-- Extract any member of the index set, even when its coefficient vanishes. -/
private theorem split_term {α N : Type*} [AddCommMonoid N] {s : Set α} {d : α → N}
    {v : N} (h : SumsOn s d v) {a : α} (ha : a ∈ s) :
    v = d a + ∑ᶠ b ∈ s \ {a}, d b := by
  have hi : insert a (s \ {a}) = s := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
  have hf : ((s \ {a}) ∩ Function.support d).Finite :=
    h.1.subset fun _ hb => ⟨hb.1.1, hb.2⟩
  exact h.2.symm.trans (by
    simpa only [hi] using finsum_mem_insert' d (show a ∉ s \ {a} from fun h => h.2 rfl) hf)

/-- The actual rational endpoint classes exhaust the label of the unitary
identity. Both coefficient expansions count its ordinary class once. -/
theorem unitaryCoefficient : UnitaryCoefficientStatement := by
  intro C F x p _ hp M B J V A D T O₁ X
  have h₁ : D.label O₁ = X :=
    (T.label_iff hp (unitaryPoint C)).mpr ((stableConjugacy C.hG C.θ).1.refl 1)
  refine ⟨h₁, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨r, hr⟩ := Alignment.rational_endpoint y
    exact ⟨T.ordinary r, ⟨r, hr, rfl⟩, fun O h => ((T.mem_fibre_iff y hr O).mp h).symm⟩
  · intro O
    constructor
    · rintro ⟨y, r, hr, rfl⟩
      exact (T.label_iff hp r).mpr ⟨y.val, hr, y.property⟩
    · obtain ⟨r, rfl⟩ := T.ordinary_surjective O
      intro h
      obtain ⟨y, hy, hs⟩ := (T.label_iff hp r).mp h
      exact ⟨⟨y, hs⟩, r, hy, rfl⟩
  · intro y
    have : IsAffineHom C.G.X.hom := C.hG.isAffineHom
    obtain ⟨r, hr⟩ := Alignment.rational_endpoint y
    rw [T.mem_fibre_iff y hr O₁, T.ordinary_eq r, Chart.returns, hr]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg geometricPoint hg.symm⟩,
      fun ⟨g, hg⟩ => ⟨g, geo_injective hg.symm⟩⟩
  · intro h
    have hs := realized_sums h h₁
    exact ⟨hs, split_term hs (a := O₁) h₁, split_term (h.1 (D.atV O₁)) (a := O₁) rfl⟩

end Langlands.Stabilization.Descent
