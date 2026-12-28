import Langlands.Endoscopy.Rigid.Global.TatePlaceProduct

/-! # Transport of local comparisons through compatible coset representatives -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.TateTower

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u

attribute [local instance] quotientIdeleAction localIdeleAction

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) {i j : Index F} (h : i ≤ j) (v : Place F)

local notation "P" => quotMap (And.left h)
local notation "p" => quotMap (atPlace_le ι h v)
local notation "Q" => j.level.Quot
local notation "U" => j.Above ι v
local notation "W" => i.Above ι v
local notation "δ" => j.incl ι v
local notation "D" => Level.Quot (j.atPlace ι v)
local notation "B" => Level.Quot (i.atPlace ι v)
local notation "J" => IdeleGroup (𝓞 j.field) j.field
local notation "m" => multiplicity ι h v
local notation "S" => i.tateSection ι v

theorem compatible_section : ∃ s : TateSection δ, ∀ b, P (s.rep b) = (S).rep (project ι h v b) := by
  classical
  choose r hr hp using fun b => exists_rep ι h v b ((S).rep (project ι h v b))
    ((S).proj _).symm
  refine ⟨⟨j.incl_injective ι v, fun b => if b = QuotientGroup.mk 1 then 1 else r b,
    ?_, by simp⟩, ?_⟩
  · intro b
    split
    · exact Eq.symm (by assumption)
    · exact hr b
  · intro b
    change P (if b = QuotientGroup.mk 1 then 1 else r b) = _
    split
    · subst b
      rw [project_mk, map_one, (S).one]
    · exact hp b

theorem step_project (s : TateSection δ) (hs : ∀ b, P (s.rep b) = (S).rep (project ι h v b))
    (q : Q) (b : U) : p (s.step q b) = (S).step (P q) (project ι h v b) := by
  apply i.incl_injective ι v
  apply mul_left_cancel (a := (S).rep (project ι h v b))
  rw [(S).rep_step, ← quotMap_incl ι h, ← hs, ← map_mul, s.rep_step, map_mul, hs,
    project_smul, map_inv]

private theorem combine {A : Type*} [CommGroup A] {a b c d e f g k l : A}
    (h₁ : a * b = c * d * e) (h₂ : e * f = g * k * l) :
    a * (b * f) = c * g * (d * k) * l := by
  rw [← mul_assoc, h₁, mul_assoc, h₂]
  ac_rfl

private theorem subtract {A : Type*} [CommGroup A] {a b c d e f g k l : A} (n : ℕ)
    (h₁ : a * b = c * d * e ^ n) (h₂ : f * g = k * l * e) :
    a * (b / g ^ n) = c / k ^ n * (d / l ^ n) * f ^ n := by
  rw [← mul_div_assoc, h₁, div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul,
    mul_assoc _ (f ^ n), ← mul_pow f g, h₂, mul_pow, mul_pow]
  ac_rfl

variable {ι}

/-- Compare entries of a fundamental cocycle with the Shapiro formula for the
prescribed local cocycle, using any normalized set of coset representatives. -/
theorem entries_shapiro (c : i.TateCocycle ι) (hc : c.IsFundamental) (a : ↥i.places)
    (s : TateSection (i.incl ι a.val)) :
    ∃ t : i.level.Quot → i.Above ι a.val → IdeleGroup (𝓞 i.field) i.field,
      ∀ q r b, (c (q,r)).val ⟨a,b⟩ * t (q*r) b = t q b * (q • t r (q⁻¹ • b)) *
        s.two (i.tateLocal ι a.val) q r b := by
  obtain ⟨z, hz⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq (hc.2 a)
  let t (q : i.level.Quot) (b : i.Above ι a.val) := (s.adjust c q b).val ⟨a,b⟩
  refine ⟨fun q b => t q b * s.induced z q b, fun q r b => ?_⟩
  have hw : i.shift ι (s.rep b)⁻¹ ⟨a,b⟩ = i.placeAt ι 1 a := by
    have he : s.rep b • i.liftPlace ι a.val = b := by
      change (QuotientGroup.mk (s.rep b * 1) : i.Above ι a.val) = b
      rw [mul_one, s.proj]
    simp only [shift, placeAt, one_smul, inv_smul_eq_iff.mpr he.symm]
  have e := congrArg (fun x : i.TateValue ι => x.val ⟨a,b⟩) (s.adjust_spec c q r b)
  simp only [Subgroup.coe_mul, Pi.mul_apply, TateValue.smul_val, hw] at e
  rw [smul_mul']
  exact combine (A := IdeleGroup (𝓞 i.field) i.field) e
    (s.two_congr (c.localComponent a) (fun _ _ => rfl) (i.tateLocal ι a.val) z hz q r b)

variable (ι) [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)]

/-- Local data for comparing Tate's second components. The lifted entry `z` at
the chosen place induces the included lower entry by taking a product over
distinct places. Its inflation agrees up to a coboundary with the appropriate
power of the larger local component. -/
def LocalComparison : Prop :=
  ∃ z : B → B → J,
    (∀ (f : U → Q), (∀ b ∈ aboveSet ι h v (i.liftPlace ι v),
      QuotientGroup.mk (f b) = b ∧ P (f b) = 1) →
      ∀ d e, ∏ b ∈ aboveSet ι h v (i.liftPlace ι v), f b • z d e =
        ideleInclusion (i.tateLocal ι v (d,e))) ∧
    ∃ t : D → J, ∀ d e, z (p d) (p e) * t (d*e) =
      t d * (d • t e) * (j.tateLocal ι v (d,e)) ^ m

theorem shapiro_comparison (hl : LocalComparison ι h v)
    (s : TateSection δ) (hs : ∀ b, P (s.rep b) = (S).rep (project ι h v b)) :
    ∃ (y : Q → Q → U → J) (u : Q → U → J),
      (∀ q r a, ∏ b ∈ aboveSet ι h v a, y q r b =
        ideleInclusion ((S).two (i.tateLocal ι v) (P q) (P r) a)) ∧
      ∀ q r b, y q r b * u (q*r) b = u q b * (q • u r (q⁻¹ • b)) *
        (s.two (j.tateLocal ι v) q r b) ^ m := by
  obtain ⟨z, hz, t, ht⟩ := hl
  let y (q r : Q) (b : U) := s.rep b • z (p (s.step q b)) (p (s.step r (q⁻¹ • b)))
  refine ⟨y, s.induced t, ?_, ?_⟩
  · intro q r a
    have hsurj : Function.Surjective P := by
      intro x
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨j.quotient σ, rfl⟩
    obtain ⟨g, hg⟩ := hsurj ((S).rep a)
    have hg' : P g • i.liftPlace ι v = a := by
      change (QuotientGroup.mk (P g * 1) : W) = _
      rw [mul_one, hg, (S).proj]
    let f (b : U) := g⁻¹ * s.rep (g • b)
    have hf (b : U) (hb : b ∈ aboveSet ι h v (i.liftPlace ι v)) :
        QuotientGroup.mk (f b) = b ∧ P (f b) = 1 := by
      constructor
      · change g⁻¹ • (QuotientGroup.mk (s.rep (g • b)) : U) = b
        rw [s.proj, inv_smul_smul]
      · dsimp only [f]
        rw [map_mul, map_inv, hs, project_smul, (mem_over _ _ _ _ _).mp hb,
          hg', hg, inv_mul_cancel]
    have he := hz f hf ((S).step (P q) a) ((S).step (P r) ((P q)⁻¹ • a))
    have e := congrArg (fun x : J => g • x) he
    rw [Finset.smul_prod', ← include_smul h, hg] at e
    refine Eq.trans ?_ e
    have eq := prod_shift ι h v (y q r) g (i.liftPlace ι v)
    rw [hg'] at eq
    rw [← eq]
    refine Finset.prod_congr rfl fun b hb => ?_
    simp only [y, step_project ι h v s hs, project_smul, map_inv, (mem_over _ _ _ _ _).mp hb,
      hg', ← mul_smul, f, mul_inv_cancel_left]
  · intro q r b
    dsimp only [y, TateSection.induced, TateSection.two]
    have hact (d : D) (x : J) : d • x = δ d • x := rfl
    rw [s.step_mul, ← smul_mul', ht, smul_mul', smul_mul', smul_pow', hact,
      ← mul_smul, s.rep_step, mul_smul]

variable {ι}

theorem entries_upper (d : j.TateCocycle ι) (hd : d.IsFundamental)
    (a : ↥i.places) (hl : LocalComparison ι h a.val) :
    ∃ t : Q → i.Above ι a.val → J, ∀ q r b,
      ideleInclusion ((i.tateSection ι a.val).two (i.tateLocal ι a.val) (P q) (P r) b) *
        t (q * r) b = t q b * (q • t r ((P q)⁻¹ • b)) * weighted h (d (q,r)).val ⟨a,b⟩ := by
  obtain ⟨s, hs⟩ := compatible_section ι h a.val
  obtain ⟨y, u, hy, hu⟩ := shapiro_comparison ι h a.val hl s hs
  let a' : ↥j.places := ⟨a.val, h.2 a.property⟩
  obtain ⟨z, hz⟩ := entries_shapiro d hd a' s
  let n := multiplicity ι h a.val
  let x (q : Q) (b : j.Above ι a.val) := u q b / z q b ^ n
  have hx (q r : Q) (b : j.Above ι a.val) : y q r b * x (q*r) b =
      x q b * (q • x r (q⁻¹ • b)) * (d (q,r)).val ⟨a',b⟩ ^ n := by
    dsimp only [x]
    rw [smul_div', smul_pow']
    exact subtract n (hu q r b) (hz q r b)
  refine ⟨fun q b => ∏ e ∈ aboveSet ι h a.val b, x q e, fun q r b => ?_⟩
  have eq := prod_shift ι h a.val (x r) q⁻¹ b
  rw [map_inv] at eq
  dsimp only
  rw [← hy, ← eq, Finset.smul_prod', weighted_eq, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e _ => hx q r e)

theorem entries (c : i.TateCocycle ι) (d : j.TateCocycle ι)
    (hc : c.IsFundamental) (hd : d.IsFundamental)
    (hl : ∀ a : ↥i.places, LocalComparison ι h a.val) :
    ∃ t : Q → i.PlacesAbove ι → J, ∀ q r w,
      ideleInclusion ((c (P q, P r)).val w) * t (q*r) w =
        t q w * (q • t r (i.shift ι (P q)⁻¹ w)) * weighted h (d (q,r)).val w := by
  choose x hx using fun a => entries_shapiro c hc a (i.tateSection ι a.val)
  choose y hy using fun a => entries_upper h d hd a (hl a)
  refine ⟨fun q w => ideleInclusion (x w.1 (P q) w.2) * y w.1 q w.2, fun q r w => ?_⟩
  have he := congrArg (ideleInclusion («L» := j.field)) (hx w.1 (P q) (P r) w.2)
  simp only [map_mul, include_smul h] at he
  dsimp only
  rw [map_mul, smul_mul']
  exact combine he (hy w.1 q r w.2)

end Langlands.Endoscopy.Rigid.Global.Index.TateTower
