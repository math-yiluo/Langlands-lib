import Langlands.Endoscopy.Rigid.Global.RatioPush
import Langlands.Endoscopy.Rigid.Global.TateCanonical

/-! # Comparing idèles at the larger level indexed by places at the smaller level -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open scoped NumberField

universe u

namespace RatioCorrection

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

local notation "K" => AlgebraicClosure F
local notation "J" => IdeleGroup (𝓞 j.field) j.field
local notation "C" => IdeleClassGroup (𝓞 j.field) j.field
local notation "Q" => j.level.Quot
local notation "W" => i.PlacesAbove ι

attribute [local instance] quotientIdeleAction quotientClassAction

private theorem cancel₁ {A : Type*} [CommGroup A] (x y z : A) :
    x / y = z / (y * (z / x)) := by
  rw [← mul_div_assoc, div_div_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  ac_rfl

private theorem cancel₂ {A : Type*} [CommGroup A] (x y z : A) :
    x = y / z / (y / (x * z)) := by
  rw [div_div_div_comm, div_self', one_div, inv_div, mul_div_cancel_right]

private theorem transitive_coboundary {X : Type u} [MulAction Q X] (o : X)
    (ht : ∀ x : X, ∃ q : Q, q • o = x) (f : Q → X → C)
    (hf : ∀ q r x, f (q * r) x = f q x * (q • f r (q⁻¹ • x))) :
    ∃ m : X → C, ∀ q x, f q x = (q • m (q⁻¹ • x)) / m x := by
  let D := MulAction.stabilizer Q o
  let δ := j.galEquiv.toMonoidHom.comp D.subtype
  have hδ : Function.Injective δ := j.galEquiv.injective.comp Subtype.val_injective
  have hfix (d : D) : (d.val)⁻¹ • o = o := D.inv_mem d.property
  have hz (d e : D) : f (d * e).val o = f d.val o * relativeIdeleClassAut F j.field
      (δ d) (f e.val o) := by
    rw [Subgroup.coe_mul, hf, hfix]
    rfl
  obtain ⟨z, hz⟩ := class_coboundary δ hδ (fun d => f d.val o) hz
  choose s hs using ht
  let m (x : X) := (s x • z) / f (s x) x
  have hm (x : X) (q : Q) (hq : q • o = x) : m x = (q • z) / f q x := by
    let d : D := ⟨(s x)⁻¹ * q, by
      change ((s x)⁻¹ * q) • o = o
      rw [mul_smul, hq, inv_smul_eq_iff.mpr (hs x).symm]
      ⟩
    have hd : s x * d.val = q := mul_inv_cancel_left _ _
    have h := hf (s x) d.val x
    rw [hd, inv_smul_eq_iff.mpr (hs x).symm, hz d] at h
    change f q x = f (s x) x * (s x • ((d.val • z) / z)) at h
    rw [h, smul_div', ← mul_smul, hd]
    dsimp only [m]
    exact cancel₁ (A := C) _ _ _
  refine ⟨m, fun q x => ?_⟩
  have h : (q * s (q⁻¹ • x)) • o = x := by rw [mul_smul, hs, smul_inv_smul]
  rw [hm x _ h, hf, mul_smul]
  dsimp only [m]
  rw [smul_div']
  exact cancel₂ (A := C) _ _ _

variable (h : i ≤ j)

private theorem places_coboundary (f : Q → W → C)
    (hf : ∀ q r w, f (q * r) w = f q w * (q • f r (i.shift ι (quotMap h.1 q)⁻¹ w))) :
    ∃ m : W → C, ∀ q w, f q w = (q • m (i.shift ι (quotMap h.1 q)⁻¹ w)) / m w := by
  have each (v : ↥i.places) : ∃ m : i.Above ι v.val → C, ∀ q a,
      f q ⟨v, a⟩ = (q • m ((quotMap h.1 q)⁻¹ • a)) / m a := by
    let _ : MulAction Q (i.Above ι v.val) := MulAction.compHom _ (quotMap h.1)
    have ht (a : i.Above ι v.val) : ∃ q : Q, q • i.liftPlace ι v.val = a := by
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective r
      refine ⟨j.quotient σ, ?_⟩
      change (QuotientGroup.mk (i.quotient σ * 1) : i.Above ι v.val) = _
      rw [mul_one]
      rfl
    have hf' (q r : Q) (a : i.Above ι v.val) :
        f (q * r) ⟨v, a⟩ = f q ⟨v, a⟩ * (q • f r ⟨v, q⁻¹ • a⟩) := by
      change _ = _ * (q • f r ⟨v, quotMap h.1 q⁻¹ • a⟩)
      rw [map_inv]
      exact hf q r ⟨v, a⟩
    obtain ⟨m, hm⟩ := transitive_coboundary (j := j) _ ht (fun q a => f q ⟨v, a⟩) hf'
    refine ⟨m, fun q a => ?_⟩
    rw [← map_inv]
    exact hm q a
  choose m hm using each
  exact ⟨fun w => m w.1 w.2, fun q w => hm w.1 q w.2⟩

private theorem discrepancy {A : Type*} [CommGroup A] {a b c d e f g k : A}
    (h₁ : a * b = c * d * e) (h₂ : a * f = g * k * e) :
    b / f = c / g * (d / k) := by
  rw [div_mul_div_comm, ← mul_div_mul_left_eq_div b f a, h₁, h₂, mul_div_mul_right_eq_div]

private theorem repair {A : Type*} [CommGroup A] (a b c d e f g : A)
    (he : a * b = c * d * e) (u : A) :
    a * (b * f / g) = c * f / u * (d * u / g) * e := by
  rw [← mul_div_assoc, ← mul_assoc, he, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- On the smaller place set, repair the idèle comparison so that the values have
the prescribed common class. The acting group and the coefficients are at the
larger level. -/
theorem correct (c d : Q → Q → W → J) (b : Q → C) (t : Q → W → J)
    (hb : ∀ q r w, j.classMap (c q r w) * b (q * r) =
      b q * (q • b r) * j.classMap (d q r w))
    (ht : ∀ q r w, c q r w * t (q * r) w =
      t q w * (q • t r (i.shift ι (quotMap h.1 q)⁻¹ w)) * d q r w) :
    ∃ u : Q → W → J, (∀ q w, j.classMap (u q w) = b q) ∧
      ∀ q r w, c q r w * u (q * r) w =
        u q w * (q • u r (i.shift ι (quotMap h.1 q)⁻¹ w)) * d q r w := by
  let f (q : Q) (w : W) := j.classMap (t q w) / b q
  have hf (q r : Q) (w : W) :
      f (q * r) w = f q w * (q • f r (i.shift ι (quotMap h.1 q)⁻¹ w)) := by
    have he := congrArg j.classMap (ht q r w)
    simp only [map_mul, classMap_smul] at he
    unfold f
    rw [smul_div']
    exact discrepancy (A := C) he (hb q r w)
  obtain ⟨m, hm⟩ := places_coboundary h f hf
  let z (w : W) := j.ideleRep (m w)
  refine ⟨fun q w => t q w * z w / (q • z (i.shift ι (quotMap h.1 q)⁻¹ w)), ?_, ?_⟩
  · intro q w
    have he : j.classMap (t q w) / b q =
        j.classMap (q • z (i.shift ι (quotMap h.1 q)⁻¹ w)) / j.classMap (z w) := by
      simp only [z, classMap_smul, classMap_ideleRep]
      exact hm q w
    rw [map_div, map_mul, div_eq_iff_eq_mul, mul_comm (b q)]
    exact (div_eq_div_iff_mul_eq_mul (G := C)).mp he
  · intro q r w
    simp only [smul_div', smul_mul', mul_smul, map_mul, mul_inv_rev, shift_mul]
    exact repair _ _ _ _ _ _ _ (ht q r w) _

/-- A family of idèles presents geometric place ratios if each quotient is
principal, with generator mapping to the specified ratio. -/
def Presents (f : W → J) (a : i.PlaceRatios ι) : Prop :=
  ∀ x y, ∃ z : j.fieldˣ, IdeleGroup.unitEmbedding (𝓞 j.field) j.field z = f x / f y ∧
    Units.map (algebraMap j.field K).toMonoidHom z = a.val x y

theorem Presents.mul {f g : W → J} {a b : i.PlaceRatios ι}
    (ha : Presents (j := j) f a) (hb : Presents (j := j) g b) :
    Presents (j := j) (fun x => f x * g x) (a * b) := by
  intro x y
  obtain ⟨z, hz, ez⟩ := ha x y
  obtain ⟨t, ht, et⟩ := hb x y
  refine ⟨z * t, ?_, ?_⟩
  · rw [map_mul, hz, ht, div_mul_div_comm]
  · rw [map_mul, ez, et]
    rfl

theorem Presents.unique {f : W → J} {a b : i.PlaceRatios ι}
    (ha : Presents (j := j) f a) (hb : Presents (j := j) f b) : a = b := by
  refine Subtype.ext (funext fun x => funext fun y => ?_)
  obtain ⟨z, hz, ez⟩ := ha x y
  obtain ⟨t, ht, et⟩ := hb x y
  rw [← ez, ← et, TateValue.principal_injective (i := j) (hz.trans ht.symm)]

theorem Presents.smul {f : W → J} {a : i.PlaceRatios ι}
    (ha : Presents (j := j) f a) (σ : Gal(K/F)) :
    Presents (j := j) (fun x => j.quotient σ • f (i.shift ι (i.quotient σ)⁻¹ x)) (σ • a) := by
  intro x y
  obtain ⟨z, hz, ez⟩ := ha (i.shift ι (i.quotient σ)⁻¹ x) (i.shift ι (i.quotient σ)⁻¹ y)
  refine ⟨Units.mapEquiv (j.galEquiv (j.quotient σ)).toRingEquiv.toMulEquiv z, ?_, ?_⟩
  · rw [← smul_div', ← hz]
    exact (Langlands.Global.AdelicFunctoriality.ideleEquiv_diagonal
      (j.galEquiv (j.quotient σ)).toRingEquiv z).symm
  · rw [PlaceRatios.smul_val, ← ez]
    exact Units.ext (quotientEquivGal_mk_apply j.level.subgroup σ _)

theorem presents_of_class {f : W → J} (o : W) (hf : ∀ x, j.classMap (f x) = j.classMap (f o)) :
    ∃ a, Presents (j := j) (i := i) (ι := ι) f a := by
  have hex (x : W) : ∃ z : j.fieldˣ, IdeleGroup.unitEmbedding (𝓞 j.field) j.field z =
      f x / f o := QuotientGroup.eq_iff_div_mem.mp (hf x)
  choose z hz using hex
  refine ⟨PlaceRatios.ofFunction (fun x => Units.map (algebraMap j.field K).toMonoidHom (z x)),
    fun x y => ⟨z x / z y, ?_, ?_⟩⟩
  · rw [map_div, hz, hz, div_div_div_cancel_right]
  · rw [map_div]
    rfl

theorem comparison (o : W) (c d : Q → Q → W → J)
    (a A : Q → Q → i.PlaceRatios ι) (hc : ∀ q r, Presents (c q r) (a q r))
    (hd : ∀ q r, Presents (d q r) (A q r)) (b : Q → C) (t : Q → W → J)
    (hb : ∀ q r w, j.classMap (c q r w) * b (q * r) =
      b q * (q • b r) * j.classMap (d q r w))
    (ht : ∀ q r w, c q r w * t (q * r) w =
      t q w * (q • t r (i.shift ι (quotMap h.1 q)⁻¹ w)) * d q r w) :
    ∃ u : Q → i.PlaceRatios ι, ∀ (σ : Gal(K/F)) (r : Q),
      a (j.quotient σ) r * u (j.quotient σ * r) =
        u (j.quotient σ) * (σ • u r) * A (j.quotient σ) r := by
  obtain ⟨v, hv, he⟩ := correct h c d b t hb ht
  choose u hu using fun q => presents_of_class (f := v q) o (fun x => (hv q x).trans (hv q o).symm)
  refine ⟨u, fun σ r => ?_⟩
  have e := (hc (j.quotient σ) r).mul (hu (j.quotient σ * r))
  rw [show (fun x => c (j.quotient σ) r x * v (j.quotient σ * r) x) =
    (fun x => v (j.quotient σ) x * (j.quotient σ • v r (i.shift ι (i.quotient σ)⁻¹ x)) *
      d (j.quotient σ) r x) from funext (he (j.quotient σ) r)] at e
  exact e.unique (((hu _).mul ((hu r).smul σ)).mul (hd _ _))

end RatioCorrection
end Langlands.Endoscopy.Rigid.Global.Index
