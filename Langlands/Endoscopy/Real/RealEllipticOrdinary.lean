import Langlands.Endoscopy.Real.RealEllipticPairingStatement
import Langlands.Endoscopy.Real.RealEllipticCohomologyProof
import Langlands.Endoscopy.Real.RealEllipticLabelProof

/-! # Ordinary cohomology of the compact elliptic torus and the twisted pairing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.EllipticCohomology.Ordinary

open EvenOrthogonal

variable {m : ℕ}

/-- Cycles for conjugation alone, without the point coordinate. -/
def cycles (m : ℕ) : Subgroup (Points m) := (MonoidHom.id _ * sigma m).ker

theorem mem_cycles {b : Points m} : b ∈ cycles m ↔ b * sigma m b = 1 := Iff.rfl

/-- Use the first-coordinate convention of the two-term complex. -/
def boundary (m : ℕ) : Points m →* cycles m where
  toFun u := ⟨u / sigma m u,mem_cycles.mpr (by
    rw [map_div,sigma_sigma,div_mul_div_cancel,div_self'])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [div_mul_div_comm])

abbrev H1 (m : ℕ) := cycles m ⧸ (boundary m).range

def classOf (m : ℕ) : cycles m →* H1 m := QuotientGroup.mk' _

/-- Equivalence of cycles in the convention `g⁻¹ σ(g)` of a conjugator. -/
theorem classOf_eq (b c : cycles m) : classOf m b = classOf m c ↔
    ∃ u, b.val / c.val = sigma m u / u := by
  have he : classOf m b = classOf m c ↔ ∃ u, boundary m u = b / c :=
    QuotientGroup.eq_iff_div_mem
  rw [he]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨sigma m u,?_⟩
    rw [sigma_sigma]
    exact (congrArg Subtype.val hu).symm
  · rintro ⟨u,hu⟩
    refine ⟨sigma m u,Subtype.ext ?_⟩
    change sigma m u / sigma m (sigma m u) = b.val / c.val
    rw [sigma_sigma,hu]

/-- Sign tuples already satisfy the cocycle condition. -/
def signs (m : ℕ) : PairSigns m →* cycles m where
  toFun r := ⟨ellipticSigns m r,mem_cycles.mpr (by
    rw [sigma_signs]
    simpa only [ellipticSigns_inv] using inv_mul_cancel (ellipticSigns m r))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem sign_classes_bijective (m : ℕ) : Function.Bijective ((classOf m).comp (signs m)) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro r hr
    obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff (signs m r) (N := (boundary m).range)).mp hr
    funext i
    have hp := boundary_pos u i
    change 0 < (↑((boundary m u).val i) : ℂ).re at hp
    rw [hu] at hp
    change 0 < (((r i : ℤ) : ℂ)).re at hp
    rcases Int.units_eq_one_or (r i) with hi | hi
    · exact hi
    · norm_num [hi] at hp
  · intro x
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective (boundary m).range x
    choose u hu using fun i => CompactBinary.complex_square (p.val i)
    let q := p / boundary m u
    have hq : q.val⁻¹ = q.val := by
      funext i
      have hz := congrFun (mem_cycles.mp p.property) i
      change p.val i * (star (p.val i))⁻¹ = 1 at hz
      rw [mul_inv_eq_one] at hz
      change (p.val i / (u i / (star (u i))⁻¹))⁻¹ = p.val i / (u i / (star (u i))⁻¹)
      rw [div_inv_eq_mul,inv_eq_iff_mul_eq_one,div_mul_div_comm,div_eq_one,
        mul_mul_mul_comm (u i),← star_mul,hu,← hz]
    obtain ⟨r,hr,_⟩ := (ellipticSigns_range _).mp hq
    refine ⟨r,?_⟩
    change classOf m (signs m r) = classOf m p
    rw [show signs m r = q from Subtype.ext hr]
    refine ((classOf_eq p q).mpr ⟨sigma m u,?_⟩).symm
    change p.val / (p.val / (u / sigma m u)) = _
    rw [div_div_cancel,sigma_sigma]

/-- Normal forms for ordinary cohomology. -/
def signEquiv (m : ℕ) : PairSigns m ≃* H1 m :=
  MulEquiv.ofBijective _ (sign_classes_bijective m)

theorem signEquiv_eq (r : PairSigns m) (p : cycles m) : signEquiv m r = classOf m p ↔
    ∃ u, p.val = ellipticSigns m r * (sigma m u / u) := by
  change classOf m (signs m r) = _ ↔ _
  rw [eq_comm,classOf_eq]
  apply exists_congr
  intro u
  change p.val / ellipticSigns m r = _ ↔ _
  rw [div_eq_iff_eq_mul,mul_comm]

/-- Forget the point in a twisted cycle. -/
def first (m : ℕ) : EllipticCohomology.cycles m →* cycles m where
  toFun p := ⟨p.val.1,mem_cycles.mpr p.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def forget (m : ℕ) : EllipticCohomology.H1 m →* H1 m :=
  QuotientGroup.lift _ ((classOf m).comp (first m)) (by
    rintro _ ⟨u,rfl⟩
    exact (QuotientGroup.eq_one_iff (boundary m u) (N := (boundary m).range)).mpr ⟨u,rfl⟩)

theorem forget_comparison (r : PairSigns m) (t : Fin m → Circle) :
    forget m (comparison m (r,t)) = signEquiv m r := rfl

/-- Pad a sign representative by the identity point. -/
def sectionSigns (m : ℕ) : H1 m →* EllipticCohomology.H1 m :=
  (comparison m).comp ((MonoidHom.inl _ _).comp (signEquiv m).symm.toMonoidHom)

theorem sectionSigns_apply (x : H1 m) :
    sectionSigns m x = comparison m ((signEquiv m).symm x,1) := rfl

theorem forget_sectionSigns (x : H1 m) : forget m (sectionSigns m x) = x := by
  rw [sectionSigns_apply,forget_comparison,MulEquiv.apply_symm_apply]

theorem ker_forget (m : ℕ) : (forget m).ker = (geometric m).range := by
  ext x
  obtain ⟨⟨r,t⟩,rfl⟩ := comparison_surjective m x
  rw [MonoidHom.mem_ker,forget_comparison]
  constructor
  · intro h
    have hr := (signEquiv m).injective (h.trans (map_one _).symm)
    subst r
    exact ⟨pad m t,geometric_apply _⟩
  · rintro ⟨u,hu⟩
    rw [← forget_comparison r t,← hu,geometric_apply,forget_comparison,map_one]

/-- Pair an ordinary class with fixed signs in the dual torus. -/
def pairing (m : ℕ) : H1 m ≃* (PairSigns m →* ℂˣ) :=
  (signEquiv m).symm.trans (MulEquiv.ofBijective _ (signLabel_bijective m))

theorem pairing_signEquiv (r : PairSigns m) : pairing m (signEquiv m r) = signLabel m r := by
  change signLabel m ((signEquiv m).symm _) = _
  rw [MulEquiv.symm_apply_apply]

variable {P : EllipticPairing.Pairing m}

/-- A normalized twisted pairing at weight zero factors through ordinary cohomology. -/
theorem pairing_forget (hP : EllipticPairing.Normalized P) (p : EllipticCohomology.H1 m)
    (s : PairSigns m) : P (EllipticWeil.normalClass m (s,1)) p = pairing m (forget m p) s := by
  obtain ⟨⟨r,t⟩,rfl⟩ := comparison_surjective m p
  rw [hP.1,forget_comparison,pairing_signEquiv,signLabel_comm]

theorem opposite_eq (hP : EllipticPairing.Normalized P) (r s : PairSigns m) :
    EllipticPairing.opposite P s r 0 1 = pairing m (signEquiv m r) s := by
  rw [hP.opposite_eq s r 0 rfl,pairing_signEquiv]
  simp [ellipticCharacter]

end Langlands.Endoscopy.Real.EllipticCohomology.Ordinary
