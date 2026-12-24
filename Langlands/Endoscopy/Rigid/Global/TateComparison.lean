import Langlands.Endoscopy.Rigid.Global.TateAssembly
import Langlands.ClassFieldTheory.Global.RelativeWeilMap
import Langlands.ClassFieldTheory.Global.IdeleClassH2OrderProof

/-! # Repairing comparison cochains in Tate's diagram

Vanishing of degree one for the idèle class group over intermediate
fields allows the correction of a family of comparison cochains to a
cochain taking values in the middle component of Tate's diagram.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois ClassFieldTheory.Global
open scoped NumberField

universe u

namespace TateSection

variable {G D A : Type*} [Group G] [Group D] [CommGroup A] [MulDistribMulAction G A]
    {δ : D →* G} (s : TateSection δ)

/-- Transport a trivialization at the identity coset to the entire orbit. -/
def transport (f : G → G ⧸ δ.range → A) (z : A) (w : G ⧸ δ.range) : A :=
  (s.rep w • z) / f (s.rep w) w

theorem transport_spec (f : G → G ⧸ δ.range → A)
    (hf : ∀ g h w, f (g * h) w = f g w * (g • f h (g⁻¹ • w)))
    (z : A) (hz : ∀ d, f (δ d) (QuotientGroup.mk 1) = (δ d • z) / z)
    (g : G) (w : G ⧸ δ.range) :
    f g w = (g • s.transport f z (g⁻¹ • w)) / s.transport f z w := by
  have hw : (s.rep w)⁻¹ • w = QuotientGroup.mk 1 := by
    have h : s.rep w • (QuotientGroup.mk 1 : G ⧸ δ.range) = w := by
      change (QuotientGroup.mk (s.rep w * 1) : G ⧸ δ.range) = w
      rw [mul_one, s.proj]
    exact (congrArg ((s.rep w)⁻¹ • ·) h.symm).trans (inv_smul_smul _ _)
  have h := congrArg (fun a => f a w) (s.rep_step g w)
  rw [hf, hf, hw, hz, smul_div', ← mul_smul, s.rep_step, mul_smul] at h
  rw [transport, transport, smul_div', div_div_div_comm, eq_div_iff_mul_eq',
    ← mul_div_assoc, ← h, mul_div_cancel_left]

end TateSection

namespace Index

section Subgroups

variable {F E D : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Group D]

/-- Idèle class vanishing on a group embedded in the relative Galois group. -/
theorem class_coboundary (δ : D →* Gal(E/F)) (hδ : Function.Injective δ)
    (f : D → IdeleClassGroup (𝓞 E) E)
    (hf : ∀ d e, f (d * e) = f d * relativeIdeleClassAut F E (δ d) (f e)) :
    ∃ z, ∀ d, f d = relativeIdeleClassAut F E (δ d) z / z := by
  let K := IntermediateField.fixedField δ.range
  let e : Gal(E/K) ≃* D := (IdeleClassH2Order.fixedFieldAutEquiv δ.range).trans
    (MonoidHom.ofInjective hδ).symm
  have he (σ : Gal(E/K)) : δ (e σ) = σ.restrictScalars F :=
    MonoidHom.apply_ofInjective_symm hδ (IdeleClassH2Order.fixedFieldAutEquiv δ.range σ)
  have h (σ τ : Gal(E/K)) : f (e (σ * τ)) = f (e σ) * relativeIdeleClassAut K E σ (f (e τ)) := by
    rw [map_mul, hf, he]
    rfl
  obtain ⟨z, hz⟩ := RelativeWeilGroup.exists_eq_div_of_cocycle (fun σ => f (e σ)) h
  refine ⟨z, fun d => ?_⟩
  obtain ⟨σ, rfl⟩ := e.surjective d
  rw [he]
  exact hz σ

end Subgroups

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "C" => IdeleClassGroup (𝓞 E) E
local notation "Q" => i.level.Quot

attribute [local instance] quotientIdeleAction quotientClassAction

theorem orbit_coboundary (v : Place F) (f : Q → i.Above ι v → C)
    (hf : ∀ q r a, f (q * r) a = f q a * (q • f r (q⁻¹ • a))) :
    ∃ m : i.Above ι v → C, ∀ q a, f q a = (q • m (q⁻¹ • a)) / m a := by
  let δ := i.galEquiv.toMonoidHom.comp (i.incl ι v)
  have hδ : Function.Injective δ := i.galEquiv.injective.comp (i.incl_injective ι v)
  let t d := f (i.incl ι v d) (QuotientGroup.mk 1)
  have ht (d e) : t (d * e) = t d * relativeIdeleClassAut F E (δ d) (t e) := by
    unfold t
    rw [map_mul, hf, TateSection.fixes]
    rfl
  obtain ⟨z, hz⟩ := class_coboundary δ hδ t ht
  exact ⟨(i.tateSection ι v).transport f z, (i.tateSection ι v).transport_spec f hf z hz⟩

theorem places_coboundary (f : Q → i.PlacesAbove ι → C)
    (hf : ∀ q r w, f (q * r) w = f q w * (q • f r (i.shift ι q⁻¹ w))) :
    ∃ m : i.PlacesAbove ι → C, ∀ q w, f q w = (q • m (i.shift ι q⁻¹ w)) / m w := by
  have h (v : ↥i.places) := orbit_coboundary (ι := ι) (i := i) v.val
    (fun q a => f q ⟨v, a⟩) (fun q r a => hf q r ⟨v, a⟩)
  choose m hm using h
  exact ⟨fun w => m w.1 w.2, fun q w => hm w.1 q w.2⟩

/-- Comparison cochains on the idèles and on their common class, before correction. -/
structure TateComparison (c d : i.TateCocycle ι) where
  global : Q → C
  ideles : Q → i.PlacesAbove ι → J
  classes : ∀ q r w, i.classMap ((c (q, r)).val w) * global (q * r) =
    global q * (q • global r) * i.classMap ((d (q, r)).val w)
  entries : ∀ q r w, (c (q, r)).val w * ideles (q * r) w =
    ideles q w * (q • ideles r (i.shift ι q⁻¹ w)) * (d (q, r)).val w

namespace TateComparison

variable {c d : i.TateCocycle ι} (x : TateComparison c d)

/-- The mismatch between the two comparisons is a one-cocycle on the places. -/
def mismatch (q : Q) (w : i.PlacesAbove ι) : C := i.classMap (x.ideles q w) / x.global q

private theorem quotient_identity {A : Type*} [CommGroup A] {a b c' d' e f g h : A}
    (h₁ : a * b = c' * d' * e) (h₂ : a * f = g * h * e) :
    b / f = c' / g * (d' / h) := by
  rw [div_mul_div_comm, ← mul_div_mul_left_eq_div b f a, h₁, h₂, mul_div_mul_right_eq_div]

theorem mismatch_cocycle (q r : Q) (w : i.PlacesAbove ι) :
    x.mismatch (q * r) w = x.mismatch q w * (q • x.mismatch r (i.shift ι q⁻¹ w)) := by
  have h := congrArg i.classMap (x.entries q r w)
  simp only [map_mul, classMap_smul] at h
  rw [mismatch, mismatch, mismatch, smul_div']
  exact quotient_identity (A := C) h (x.classes q r w)

/-- A primitive of the discrepancy, lifted to idèles. -/
def primitive (w : i.PlacesAbove ι) : J :=
  i.ideleRep (Classical.choose (places_coboundary x.mismatch x.mismatch_cocycle) w)

theorem primitive_spec (q : Q) (w : i.PlacesAbove ι) :
    i.classMap (x.ideles q w) / x.global q =
      i.classMap (q • x.primitive (i.shift ι q⁻¹ w)) / i.classMap (x.primitive w) := by
  rw [classMap_smul, primitive, primitive, classMap_ideleRep, classMap_ideleRep]
  exact Classical.choose_spec (places_coboundary x.mismatch x.mismatch_cocycle) q w

def corrected (q : Q) (w : i.PlacesAbove ι) : J :=
  x.ideles q w * x.primitive w / (q • x.primitive (i.shift ι q⁻¹ w))

private theorem cross_mul {A : Type*} [CommGroup A] {a b c' d' : A}
    (h : a / b = c' / d') : a * d' = c' * b :=
  div_eq_div_iff_mul_eq_mul.mp h

theorem corrected_class (q : Q) (w : i.PlacesAbove ι) :
    i.classMap (x.corrected q w) = x.global q := by
  rw [corrected, map_div, map_mul, div_eq_iff_eq_mul, mul_comm (x.global q)]
  exact cross_mul (A := C) (x.primitive_spec q w)

/-- A comparison with values in the middle component of Tate's diagram. -/
def cochain (q : Q) : i.TateValue ι :=
  ⟨x.corrected q, fun a b => (x.corrected_class q a).trans (x.corrected_class q b).symm⟩

private theorem rearrange {A : Type*} [CommGroup A] (a b c' d' e f g : A)
    (h : a * b = c' * d' * e) (u : A) :
    a * (b * f / g) = c' * f / u * (d' * u / g) * e := by
  rw [← mul_div_assoc, ← mul_assoc, h, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem cochain_spec (q r : Q) :
    c (q, r) * x.cochain (q * r) = x.cochain q * (q • x.cochain r) * d (q, r) := by
  refine Subtype.ext (funext fun w => ?_)
  change (c (q, r)).val w * x.corrected (q * r) w =
    x.corrected q w * (q • x.corrected r (i.shift ι q⁻¹ w)) * (d (q, r)).val w
  simp only [corrected, smul_div', smul_mul', mul_smul, mul_inv_rev, shift_mul]
  exact rearrange _ _ _ _ _ _ _ (x.entries q r w) _

include x in
theorem class_eq : c.cohomologyClass = d.cohomologyClass :=
  NormalizedTwoCocycle.cohomologyClass_eq_of_cochain c d x.cochain x.cochain_spec

end TateComparison

end Index

end Langlands.Endoscopy.Rigid.Global
