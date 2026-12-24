import Langlands.Endoscopy.Real.ProductRealPlaneOrbit
import Langlands.Endoscopy.Real.RealEllipticSignatureProof
import Langlands.Endoscopy.Real.RealEllipticStableProof

/-! # Sign labels inside a geometric orbit of real rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (Half full det special)

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z r b : PairSigns m}
    {e : Chart d z} {f : Chart d r} {c : Chart d b}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {B : ComplexChart f} {C : ComplexChart c}
    {a : Torus s} {u : Coordinates s} {δ γ : full m d}

/-- Match the fixed list of circle values in a chart of the indicated signs
and the same complex orientation as the reference chart. -/
def RotationMark (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (a : Torus s)
    (δ : full m d) (r : PairSigns m) : Prop :=
  ∃ (f : Chart d r) (B : ComplexChart f), E.Stable B ∧ δ = f.rotate (a ∘ chamberOrder hn)

/-- All real points of the geometric orbit which admit a real elliptic plane chart. -/
def RotationOrbit (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (a : Torus s) :
    Set (full m d) := {δ | ∃ (r : PairSigns m) (f : Chart d r) (B : ComplexChart f)
      (u : Coordinates s), ExtendsReal (chartRotation hn B u) δ ∧
        SOConjugate (chartRotation hn E (coords a)) (chartRotation hn B u)}

variable {hn E}

theorem RotationMark.mem (h : RotationMark hn E a δ r) : δ ∈ RotationOrbit hn E a := by
  obtain ⟨f,B,⟨g,hg⟩,rfl⟩ := h
  exact ⟨r,f,B,coords a,B.rotate_real _,g,hg _⟩

theorem RotationMark.signature (h : RotationMark hn E a δ r) : positivePlanes r = positivePlanes z := by
  obtain ⟨f,_⟩ := h
  have h1 := ((realEllipticSignature m d).1 r).mp ⟨f⟩
  have h2 := ((realEllipticSignature m d).1 z).mp ⟨e⟩
  omega

theorem RotationMark.conjugate (h : RotationMark hn E a δ r) (hg : SOConjugate δ γ) :
    RotationMark hn E a γ r := by
  obtain ⟨f,B,hB,rfl⟩ := h
  obtain ⟨g,hg⟩ := hg
  obtain ⟨F⟩ := realEllipticComplexification m d r (f.conjugate g.val)
  have hf : ExtendsReal (B.transition F) g.val := by
    intro x
    simpa only [Chart.conjugate_transport] using B.transition_real F rfl x
  refine ⟨_,F,?_,?_⟩
  · apply (realEllipticStable.stable_iff E F).mpr
    have hd : det m (complexUnit d) (B.transition F) = 1 := hf.special_iff.mpr g.property
    rw [← E.transition_mul B F, map_mul, hd, one_mul]
    exact (realEllipticStable.stable_iff E B).mp hB
  · exact mul_right_cancel (hg.symm.trans (f.conjugate_intertwines g.val _))

theorem planeSigns_eq_of_fixed {t : Coordinates s} (ht : denominator t ≠ 0)
    {p : Move s} (hp : t = act p t) (r : PairSigns m) (hn : s.NO = 2 * (m + 1)) :
    planeSigns hn p r = r := by
  have hid (i : Index s) : p.1 i = i := by
    have he := congrFun hp i
    apply traceCoord_injective ht
    change traceCoord (t (p.1 i)) = traceCoord (t i)
    conv => rhs; rw [he]
    simp only [act]
    split <;> simp [traceCoord_inv]
  funext i
  change r ((chamberOrder hn).symm (p.1 (chamberOrder hn i))) = r i
  rw [hid,Equiv.symm_apply_apply]

/-- For a nonzero denominator the sign assignment classifies real conjugacy. -/
theorem RotationMark.conjugate_iff (ht : denominator (coords a) ≠ 0)
    (h : RotationMark hn E a δ r) (h' : RotationMark hn E a γ b) : SOConjugate δ γ ↔ r = b := by
  obtain ⟨f,B,hB,rfl⟩ := h
  obtain ⟨c,C,hC,rfl⟩ := h'
  constructor
  · intro hg
    obtain ⟨p,hp,_,hs⟩ := (real_conjugate_iff_planeMatch (t := coords a) (u := coords a)
      hn B C ht (B.rotate_real _) (C.rotate_real _)).mp hg
    exact hs.symm.trans (planeSigns_eq_of_fixed ht hp b hn)
  · rintro rfl
    have hd : det m (complexUnit d) (B.transition C) = 1 := by
      have hd' := (realEllipticStable.stable_iff E C).mp hC
      rwa [← E.transition_mul B C, map_mul, (realEllipticStable.stable_iff E B).mp hB,
        mul_one] at hd'
    have hf : ExtendsReal (B.transition C) (f.transport c rfl) := B.transition_real C rfl
    exact ⟨⟨_,hf.special_iff.mp hd⟩, f.transport_intertwines c rfl _⟩

/-- Each signature of the correct size occurs. -/
theorem exists_rotationMark (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (a : Torus s)
    (hr : positivePlanes r = positivePlanes z) : ∃ δ, RotationMark hn E a δ r := by
  have he := ((realEllipticSignature m d).1 z).mp ⟨e⟩
  obtain ⟨f,B,hs⟩ := (realEllipticStable.range E realEllipticComplexification
    realEllipticSignature r).mpr (by rw [hr,he])
  exact ⟨_,f,B,hs,rfl⟩

/-- Transport the target plane signs back to the fixed list of source angles. -/
theorem mark_of_orbit (ht : denominator (coords a) ≠ 0) (h : δ ∈ RotationOrbit hn E a) :
    ∃ r, RotationMark hn E a δ r := by
  obtain ⟨r,f,B,u,hu,hg⟩ := h
  obtain ⟨p,hp,hd⟩ := (soConjugate_iff_planeChange hn E B ht).mp hg
  let b := planeSigns hn p r
  have hb : 2 * positivePlanes b = positiveIndex m d := by
    have he : positivePlanes b = positivePlanes r :=
      Fintype.card_congr ((planeOrder hn p).subtypeEquiv fun _ => Iff.rfl)
    rw [he]
    exact ((realEllipticSignature m d).1 r).mp ⟨f⟩
  obtain ⟨c,C,hC⟩ := (realEllipticStable.range E realEllipticComplexification
    realEllipticSignature b).mpr hb
  have hc : RotationMark hn E a (c.rotate (a ∘ chamberOrder hn)) b := ⟨c,C,hC,rfl⟩
  refine ⟨b,hc.conjugate ?_⟩
  apply (real_conjugate_iff_planeMatch hn C B ht (C.rotate_real _) hu).mpr
  refine ⟨p,hp,?_,rfl⟩
  change det m _ _ = 1 at hd ⊢
  have he := congrArg Units.val hd
  rw [planeChange_det,← E.transition_mul C B,map_mul,
    (realEllipticStable.stable_iff E C).mp hC,mul_one] at he
  exact Units.ext ((planeChange_det hn C B p).trans he)

/-- Sign assignments with the prescribed number of positive planes. -/
abbrev RotationSigns (z : PairSigns m) := {r : PairSigns m // positivePlanes r = positivePlanes z}

/-- Real special orthogonal conjugacy on the charted part of the geometric orbit. -/
def rotationSetoid (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (a : Torus s) :
    Setoid (RotationOrbit hn E a) where
  r x y := SOConjugate x.val y.val
  iseqv := by
    constructor
    · exact fun _ => ⟨1,(one_mul _).trans (mul_one _).symm⟩
    · rintro x y ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g.val⁻¹ * y.val = x.val * g.val⁻¹
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hg,mul_assoc,mul_inv_cancel,mul_one]
    · rintro x y w ⟨g,hg⟩ ⟨h,hh⟩
      refine ⟨h * g,?_⟩
      change h.val * g.val * x.val = w.val * (h.val * g.val)
      rw [mul_assoc,hg,← mul_assoc,hh,mul_assoc]

/-- The sign vector of a charted point in the geometric orbit. -/
def rotationSigns (ht : denominator (coords a) ≠ 0) (x : RotationOrbit hn E a) : RotationSigns z :=
  ⟨_,(mark_of_orbit ht x.property).choose_spec.signature⟩

theorem rotationSigns_spec (ht : denominator (coords a) ≠ 0) (x : RotationOrbit hn E a) :
    RotationMark hn E a x.val (rotationSigns ht x).val :=
  (mark_of_orbit ht x.property).choose_spec

theorem rotationSigns_eq_iff (ht : denominator (coords a) ≠ 0) (x y : RotationOrbit hn E a) :
    rotationSigns ht x = rotationSigns ht y ↔ SOConjugate x.val y.val := by
  rw [← Subtype.val_inj]
  exact ((rotationSigns_spec ht x).conjugate_iff ht (rotationSigns_spec ht y)).symm

/-- Classification of the charted real conjugacy classes in a regular geometric orbit. -/
def rotationClassEquiv (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ht : denominator (coords a) ≠ 0) :
    Quotient (rotationSetoid hn E a) ≃ RotationSigns z := by
  let L : Quotient (rotationSetoid hn E a) → RotationSigns z :=
    Quotient.lift (rotationSigns ht) (fun x y h => (rotationSigns_eq_iff ht x y).mpr h)
  apply Equiv.ofBijective L
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact fun h => Quotient.sound ((rotationSigns_eq_iff ht x y).mp h)
  · intro r
    obtain ⟨δ,h⟩ := exists_rotationMark hn E a r.property
    let x : RotationOrbit hn E a := ⟨δ,h.mem⟩
    refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
    exact ((rotationSigns_spec ht x).conjugate_iff ht h).mp ⟨1,(one_mul _).trans (mul_one _).symm⟩

theorem card_rotationSigns (z : PairSigns m) :
    Fintype.card (RotationSigns z) = Nat.choose (m + 1) (positivePlanes z) := by
  let pos (r : PairSigns m) := Finset.univ.filter fun i => r i = 1
  have hcard (r : PairSigns m) : (pos r).card = positivePlanes r :=
    (Fintype.card_subtype _).symm
  let signs (p : Finset (Half m)) : PairSigns m := fun i => if i ∈ p then 1 else -1
  have hs (p : Finset (Half m)) : pos (signs p) = p := by
    ext i
    by_cases hi : i ∈ p <;> simp [pos, signs, hi]
  have hp (r : PairSigns m) : signs (pos r) = r := by
    funext i
    rcases Int.units_eq_one_or (r i) with hi | hi <;> simp [pos, signs, hi]
  calc
    _ = Fintype.card {p : Finset (Half m) // p.card = positivePlanes z} := by
      refine Fintype.card_congr
        { toFun := fun r => ⟨pos r.val,(hcard r.val).trans r.property⟩
          invFun := fun p => ⟨signs p.val,by rw [← hcard,hs,p.property]⟩
          left_inv := fun r => Subtype.ext (hp r.val)
          right_inv := fun p => Subtype.ext (hs p.val) }
    _ = _ := by rw [Fintype.card_finset_len]; simp [EvenOrthogonal.Half]

theorem card_rotationClasses (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ht : denominator (coords a) ≠ 0) :
    Nat.card (Quotient (rotationSetoid hn E a)) = Nat.choose (m + 1) (positivePlanes z) := by
  rw [Nat.card_congr (rotationClassEquiv hn E ht),Nat.card_eq_fintype_card,card_rotationSigns]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
