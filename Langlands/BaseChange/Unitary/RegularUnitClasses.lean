import Langlands.BaseChange.Unitary.RegularUnitFundamentalLemmaStatement
import Langlands.BaseChange.Unitary.KottwitzFixedCosetsStatement

/-! Finite class representatives from the square classes of self-adjoint centralizer units. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula

universe u v

/-- The twisted conjugacy relation restricted to a set of elements. -/
def restrictedConjugacy {H : Type*} [Group H] (θ : H →* H) (X : Set H) : Setoid X where
  r x y := IsTwistedConjugate ⊤ θ x.val y.val
  iseqv := by
    constructor
    · intro x
      exact ⟨1, Subgroup.mem_top _, twistedConj_one θ _⟩
    · rintro x y ⟨g, -, hg⟩
      refine ⟨g⁻¹, Subgroup.mem_top _, ?_⟩
      change twistedConj θ g x.val = y.val at hg
      change twistedConj θ g⁻¹ y.val = x.val
      rw [← hg, twistedConj_mul, mul_inv_cancel, twistedConj_one]
    · rintro x y z ⟨g, -, hg⟩ ⟨h, -, hh⟩
      refine ⟨g * h, Subgroup.mem_top _, ?_⟩
      change twistedConj θ g x.val = y.val at hg
      change twistedConj θ (g * h) x.val = z.val
      rwa [← twistedConj_mul, hg]

/-- A finite family of codes whose fibres lie in twisted conjugacy classes gives a
family of distinct representatives. -/
theorem nonempty_representatives_of_codes {H I : Type*} [Group H] [Finite I]
    {θ : H →* H} {X : Set H} (code : X → I)
    (hcode : ∀ x y, code x = code y → IsTwistedConjugate ⊤ θ x.val y.val) :
    Nonempty (ConjugacyRepresentatives θ X) := by
  classical
  let r := restrictedConjugacy θ X
  let f : Set.range code → Quotient r := fun i => Quotient.mk r i.property.choose
  have hf : Function.Surjective f := by
    refine Quotient.ind' fun x => ?_
    let i : Set.range code := ⟨code x, x, rfl⟩
    exact ⟨i, Quotient.sound (hcode _ _ i.property.choose_spec)⟩
  let : Finite (Quotient r) := Finite.of_surjective f hf
  let e := Finite.equivFin (Quotient r)
  exact ⟨{
    count := Nat.card (Quotient r)
    rep := fun i => (e.symm i).out
    covers := fun x => ⟨e (Quotient.mk r x), Quotient.exact (by
      show Quotient.mk r ((e.symm (e (Quotient.mk r x))).out) = Quotient.mk r x
      rw [e.symm_apply_apply, Quotient.out_eq])⟩
    distinct := fun i j h => e.symm.injective (by
      have he : Quotient.mk r (e.symm i).out = Quotient.mk r (e.symm j).out :=
        Quotient.sound h
      simpa only [Quotient.out_eq] using he) }⟩

abbrev squareSubgroup (A : Type*) [CommGroup A] := (powMonoidHom 2 : A →* A).range

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u,v} n)

/-- The ambient centralizer of the chosen unitary element. -/
abbrev linearCentralizer (γ : D.G) : Subgroup D.H := Subgroup.centralizer {(γ : D.H)}

theorem mem_linearCentralizer_iff {γ : D.G} {s : D.H} :
    s ∈ D.linearCentralizer γ ↔ Commute s γ.val :=
  Subgroup.mem_centralizer_singleton_iff

/-- The linear centralizer is commutative at regular elements. -/
abbrev linearCentralizerCommGroup {γ : D.G} (hγ : D.IsRegularSemisimple γ.val) :
    CommGroup (D.linearCentralizer γ) where
  __ := (inferInstance : Group (D.linearCentralizer γ))
  mul_comm a b := Subtype.ext (Commute.units_of_val
    (D.commute_of_commute_regular hγ
      ((D.mem_linearCentralizer_iff).mp a.property).units_val
      ((D.mem_linearCentralizer_iff).mp b.property).units_val)).eq

variable {D} (γ : D.G)

/-- The twist preserves the centralizer of a unitary element. -/
def linearCentralizerTwist : MulAut (D.linearCentralizer γ) :=
  restrictAut D.twist (D.linearCentralizer γ) fun x => by
    simp only [D.mem_linearCentralizer_iff]
    constructor
    · intro h
      simpa only [D.twist_twist, D.twist_coe_G] using h.map D.twist
    · intro h
      simpa only [D.twist_coe_G] using h.map D.twist

variable (hγ : D.IsRegularSemisimple γ.val)

private theorem linearCentralizerTwist_twist (x : D.linearCentralizer γ) :
    linearCentralizerTwist γ (linearCentralizerTwist γ x) = x :=
  Subtype.ext (D.twist_twist x.val)

private theorem linearCentralizerAdjoint_involutive :
    Function.Involutive (fun x : D.linearCentralizer γ => (linearCentralizerTwist γ x)⁻¹) :=
  fun x => by
    change (linearCentralizerTwist γ ((linearCentralizerTwist γ x)⁻¹))⁻¹ = x
    rw [map_inv, linearCentralizerTwist_twist, inv_inv]

/-- On the regular centralizer, inversion composed with the twist is the adjoint
as a group automorphism. -/
def centralizerAdjoint : MulAut (D.linearCentralizer γ) where
  toFun x := (linearCentralizerTwist γ x)⁻¹
  invFun x := (linearCentralizerTwist γ x)⁻¹
  left_inv := linearCentralizerAdjoint_involutive γ
  right_inv := linearCentralizerAdjoint_involutive γ
  map_mul' x y := by
    rw [map_mul, mul_inv_rev]
    exact (D.linearCentralizerCommGroup hγ).mul_comm _ _

@[simp] theorem centralizerAdjoint_val (x : D.linearCentralizer γ) :
    ((centralizerAdjoint γ hγ x : D.linearCentralizer γ) : D.H) = (D.twist x.val)⁻¹ := rfl

abbrev selfAdjointCentralizer := fixedSubgroup (centralizerAdjoint γ hγ)

instance : CommGroup (selfAdjointCentralizer γ hγ) where
  __ := (inferInstance : Group (selfAdjointCentralizer γ hγ))
  mul_comm a b := Subtype.ext ((D.linearCentralizerCommGroup hγ).mul_comm a.val b.val)

private theorem conjugatorParameter_commute {x : D.G} {h : D.H}
    (hh : h * γ.val * h⁻¹ = x.val) : Commute (h⁻¹ * D.twist h) γ.val := by
  have he := congrArg D.twist hh
  simp only [map_mul, map_inv, D.twist_coe_G] at he
  show h⁻¹ * D.twist h * γ.val = γ.val * (h⁻¹ * D.twist h)
  calc
    _ = h⁻¹ * (D.twist h * γ.val * (D.twist h)⁻¹) * D.twist h := by group
    _ = _ := by rw [he, ← hh]; group

/-- The self-adjoint centralizer unit measuring the defect of a linear conjugator. -/
def conjugatorParameter {x : D.G} (h : D.H) (hh : h * γ.val * h⁻¹ = x.val) :
    selfAdjointCentralizer γ hγ := by
  let t : D.linearCentralizer γ :=
    ⟨h⁻¹ * D.twist h, (D.mem_linearCentralizer_iff).mpr (conjugatorParameter_commute γ hh)⟩
  refine ⟨t, Subtype.ext ?_⟩
  change (D.twist (h⁻¹ * D.twist h))⁻¹ = h⁻¹ * D.twist h
  simp

private theorem ordinary_conjugate_of_parameter {x y : D.G} (a b : D.H)
    (ha : a * γ.val * a⁻¹ = x.val) (hb : b * γ.val * b⁻¹ = y.val)
    (h : (conjugatorParameter γ hγ a ha : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _) =
      (conjugatorParameter γ hγ b hb : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _)) :
    IsTwistedConjugate ⊤ (MonoidHom.id D.G) x y := by
  obtain ⟨s, hs⟩ := QuotientGroup.eq.mp h
  let v : D.H := s.val.val
  have hv : D.twist v = v⁻¹ := by
    have he := congrArg Subtype.val s.property
    change (D.twist v)⁻¹ = v at he
    exact inv_eq_iff_eq_inv.mp he
  have hcomm : Commute v γ.val := (D.mem_linearCentralizer_iff).mp s.val.property
  have hp := congrArg (fun z : selfAdjointCentralizer γ hγ => z.val.val) hs
  change v ^ 2 = (a⁻¹ * D.twist a)⁻¹ * (b⁻¹ * D.twist b) at hp
  have hp' : b⁻¹ * D.twist b = a⁻¹ * D.twist a * v ^ 2 := by rw [hp]; group
  have hc : Commute v (a⁻¹ * D.twist a) := Commute.units_of_val
    (D.commute_of_commute_regular hγ hcomm.units_val (conjugatorParameter_commute γ ha).units_val)
  let g : D.H := a * v⁻¹ * b⁻¹
  have hg : g ∈ D.G := by
    rw [D.mem_G_iff]
    change D.twist (a * v⁻¹ * b⁻¹) = a * v⁻¹ * b⁻¹
    simp only [map_mul, map_inv, hv, inv_inv]
    have he : D.twist b = b * (a⁻¹ * D.twist a) * v ^ 2 := by
      calc
        _ = b * (b⁻¹ * D.twist b) := by group
        _ = _ := by rw [hp', ← mul_assoc]
    rw [he]
    have hw : Commute ((a⁻¹ * D.twist a)⁻¹) (v⁻¹) := hc.symm.inv_inv
    calc
      _ = D.twist a * (v⁻¹ * (a⁻¹ * D.twist a)⁻¹) * b⁻¹ := by group
      _ = _ := by rw [← hw.eq]; group
  refine ⟨⟨g, hg⟩, Subgroup.mem_top _, Subtype.ext ?_⟩
  change g⁻¹ * x.val * g = y.val
  rw [← ha, ← hb]
  calc
    _ = b * (v * γ.val * v⁻¹) * b⁻¹ := by dsimp [g]; group
    _ = _ := by rw [hcomm.eq]; group

/-- In a regular stable class the square classes of self-adjoint centralizer
units bound the number of ordinary conjugacy classes. -/
theorem ordinaryRegularRepresentatives
    [Finite (selfAdjointCentralizer γ hγ ⧸ squareSubgroup _)] :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id D.G)
      {x : D.G | ∃ h : D.H, MulAut.conj h γ.val = x.val}) := by
  classical
  let X : Set D.G := {x | ∃ h : D.H, MulAut.conj h γ.val = x.val}
  let code (x : X) : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _ :=
    conjugatorParameter γ hγ x.property.choose x.property.choose_spec
  exact nonempty_representatives_of_codes code fun x y h =>
    ordinary_conjugate_of_parameter γ hγ _ _ x.property.choose_spec y.property.choose_spec h

private theorem commute_of_norm_eq {δ : D.H} (hδ : D.norm δ = γ.val) : Commute δ γ.val := by
  have he : δ * D.twist (D.norm δ) * δ⁻¹ = D.norm δ := by
    change δ * D.twist (δ * D.twist δ) * δ⁻¹ = δ * D.twist δ
    rw [map_mul, D.twist_twist]
    group
  rw [hδ, D.twist_coe_G, mul_inv_eq_iff_eq_mul] at he
  exact he

private def normParameter {δ d : D.H} (hδ : D.norm δ = γ.val) (hd : D.norm d = γ.val) :
    selfAdjointCentralizer γ hγ := by
  have h1 := commute_of_norm_eq γ hδ
  have h2 := commute_of_norm_eq γ hd
  let t : D.linearCentralizer γ := ⟨δ * d⁻¹, (D.mem_linearCentralizer_iff).mpr (h1.mul_left h2.inv_left)⟩
  refine ⟨t, Subtype.ext ?_⟩
  change (D.twist (δ * d⁻¹))⁻¹ = δ * d⁻¹
  have hh (z : D.H) (hz : D.norm z = γ.val) : D.twist z = z⁻¹ * γ.val := by
    change z * D.twist z = γ.val at hz
    rw [← hz, inv_mul_cancel_left]
  rw [map_mul, map_inv, hh δ hδ, hh d hd]
  calc
    _ = d⁻¹ * δ := by group
    _ = _ := (Commute.units_of_val
      (D.commute_of_commute_regular hγ h2.inv_left.units_val h1.units_val)).eq

private theorem twisted_conjugate_of_parameter {δ ε d : D.H}
    (hδ : D.norm δ = γ.val) (hε : D.norm ε = γ.val) (hd : D.norm d = γ.val)
    (h : (normParameter γ hγ hδ hd : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _) =
      (normParameter γ hγ hε hd : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _)) :
    IsTwistedConjugate ⊤ D.twist.toMonoidHom δ ε := by
  obtain ⟨s, hs⟩ := QuotientGroup.eq.mp h
  let v : D.H := s.val.val
  have hv : D.twist v = v⁻¹ := by
    have he := congrArg Subtype.val s.property
    change (D.twist v)⁻¹ = v at he
    exact inv_eq_iff_eq_inv.mp he
  have hp := congrArg (fun z : selfAdjointCentralizer γ hγ => z.val.val) hs
  change v ^ 2 = (δ * d⁻¹)⁻¹ * (ε * d⁻¹) at hp
  have hc (z : D.H) (hz : Commute z γ.val) : Commute v z := Commute.units_of_val
    (D.commute_of_commute_regular hγ ((D.mem_linearCentralizer_iff).mp s.val.property).units_val hz.units_val)
  refine ⟨v⁻¹, Subgroup.mem_top _, ?_⟩
  change v⁻¹⁻¹ * δ * D.twist v⁻¹ = ε
  rw [inv_inv, map_inv, hv, inv_inv, (hc δ (commute_of_norm_eq γ hδ)).eq, mul_assoc, ← pow_two, hp]
  calc
    _ = δ * d * (δ⁻¹ * ε) * d⁻¹ := by group
    _ = _ := by
      have hdδ := Commute.units_of_val (D.commute_of_commute_regular hγ
        (commute_of_norm_eq γ hd).units_val (commute_of_norm_eq γ hδ).units_val)
      have hdε := Commute.units_of_val (D.commute_of_commute_regular hγ
        (commute_of_norm_eq γ hd).units_val (commute_of_norm_eq γ hε).units_val)
      calc
        _ = d * ε * d⁻¹ := by rw [← hdδ.eq]; group
        _ = _ := by rw [hdε.eq]; group

/-- The square classes of self-adjoint centralizer units also bound the number
of twisted conjugacy classes in the regular stable norm fibre. -/
theorem twistedRegularRepresentatives
    [Finite (selfAdjointCentralizer γ hγ ⧸ squareSubgroup _)] :
    Nonempty (ConjugacyRepresentatives D.twist.toMonoidHom
      {δ : D.H | ∃ h : D.H, MulAut.conj h γ.val = D.norm δ}) := by
  classical
  let Y : Set D.H := {δ | ∃ h : D.H, MulAut.conj h γ.val = D.norm δ}
  have normLift (δ : Y) : ∃ ε : D.H, IsTwistedConjugate ⊤ D.twist.toMonoidHom δ.val ε ∧
      D.norm ε = γ.val := by
    obtain ⟨h, hh⟩ := δ.property
    refine ⟨twistedConj D.twist h δ.val, ⟨h, Subgroup.mem_top _, rfl⟩, ?_⟩
    rw [D.norm_twistedConj, ← hh, MulAut.conj_apply]
    group
  by_cases hn : Nonempty Y
  · obtain ⟨δ₀⟩ := hn
    obtain ⟨d, -, hd⟩ := normLift δ₀
    let code (δ : Y) : selfAdjointCentralizer γ hγ ⧸ squareSubgroup _ :=
      normParameter γ hγ (normLift δ).choose_spec.2 hd
    refine nonempty_representatives_of_codes code fun x y h => ?_
    have hx := (normLift x).choose_spec
    have hy := (normLift y).choose_spec
    let r := restrictedConjugacy D.twist.toMonoidHom Y
    have hm (ε : D.H) (hε : D.norm ε = γ.val) : ε ∈ Y := ⟨1, by simp [hε]⟩
    let x' : Y := ⟨_, hm _ hx.2⟩
    let y' : Y := ⟨_, hm _ hy.2⟩
    exact r.trans (b := x') hx.1 <| r.trans (b := y')
      (twisted_conjugate_of_parameter γ hγ hx.2 hy.2 hd h) (r.symm hy.1)
  · let code : Y → Unit := fun _ => ()
    exact nonempty_representatives_of_codes code fun x _ _ => (hn ⟨x⟩).elim

end UnramifiedUnitaryDatum
end Langlands.BaseChange.Unitary
