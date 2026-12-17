import Langlands.Endoscopy.Real.UnitaryPrescription
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # A single CM field with spherical finite data for the unitary comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.Unitary

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Langlands.ClassFieldTheory.Global
open scoped IsMulCommutative Classical

universe u

section Quadratic

variable (K E : Type u) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

local instance : FiniteDimensional K E :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

local instance : IsAbelianGalois K E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := E ≃ₐ[K] E)).mul_comm x y⟩

private theorem sign_eq_one_of_artin (a : IdeleGroup K)
    (ha : globalArtinMonoidHom (K := K) (L := E) a = 1) :
    quadraticIdeleNormSign K E a = 1 := by
  classical
  change (if quadraticIdeleNormObstruction K E a = 1 then (1 : ℂ) else -1) = 1
  apply ite_eq_left
  unfold quadraticIdeleNormObstruction
  rw [arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin,
    arithmeticGlobalArtinMonoidHom_apply, ha, inv_one]

/-- Evaluation on the diagonal with every exceptional prime retained. -/
theorem principalProduct (x : Kˣ) (S : Finset (Prime K))
    (hS : ∀ v ∉ S, Unramified K E v ∧
      IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x) ∈
        (v.adicCompletionIntegers K).units) :
    (∏ v, omegaArch K E v (IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K x))) *
      (∏ v ∈ S, omegaFin K E v (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x))) = 1 := by
  have h := chosenLocalArtin_product_principalIdele (L := E) x
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro v hv
    by_contra hn
    exact hv (chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
      (L := E) v _ (hS v hn).2 ((hS v hn).1 _ (finitePlaceExtensionCentre_liesOver v _))))] at h
  simp only [omegaArch, omegaFin, MonoidHom.comp_apply, ← map_prod, ← map_mul]
  apply sign_eq_one_of_artin
  simpa only [map_mul, map_prod, globalArtinMonoidHom_infinitePlaceIdele,
    globalArtinMonoidHom_finitePlaceIdele] using h

variable [IsTotallyReal K] [IsTotallyComplex E]

/-- The archimedean and exceptional signs must cancel on diagonal `-1`. -/
theorem minusOneReciprocity (S : Finset (Prime K))
    (hS : ∀ v ∉ S, Unramified K E v) :
    (-1 : ℂ) ^ Module.finrank ℚ K * (∏ v ∈ S, omegaFin K E v (-1)) = 1 := by
  have hf (v : Prime K) :
      IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K (-1)) = -1 := by
    apply Units.ext
    rw [IdeleGroup.finiteComponent_principalIdele]
    change algebraMap K (v.adicCompletion K) (-1) = -1
    rw [map_neg, map_one]
  have hi (v : InfinitePlace K) :
      IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K (-1)) = -1 := by
    apply Units.ext
    rw [IdeleGroup.infiniteComponent_principalIdele]
    change algebraMap K v.Completion (-1) = -1
    rw [map_neg, map_one]
  have h := principalProduct K E (-1) S (fun v hv => ⟨hS v hv, by
    rw [hf, HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    simp⟩)
  simpa only [hi, hf, archProduct] using h

theorem evenDegreeOfUnramified (h : ∀ v, Unramified K E v) : Even (Module.finrank ℚ K) := by
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  simpa only [Finset.prod_empty, mul_one] using
    (minusOneReciprocity K E ∅ (fun v _ => h v))

end Quadratic

open Parameter Parameter.GlobalGL Parameter.LocalKind

/-- A single pointed field with no exceptional finite data. Auxiliary real profiles are
indexed independently. The gap bound uses the doubled weights of `Datum.Profile`. -/
structure SphericalPrescription {D : Datum} (P : D.Profile) (r t : ℕ) {F : Base.{u}}
    (A : F.Artin) (X : F.Characters D) (Q : F.Aux → D.Profile) : Prop where
  many : max 2 r ≤ Module.finrank ℚ F.K
  empty : F.S = ∅
  laws : CharacterLaws F.K F.E
  gap : ∀ a, (Q a).Gap t
  realized : X.Realized A (F.profileAt P Q)

/-- The single-field input for a comparison with independent auxiliary normalization.
Both the field and all finite and infinite components of the characters are sought together. -/
def SingleFieldPrescriptionStatement : Prop :=
  ∀ (D : Datum) (P : D.Profile) (r t : ℕ), ∃ (F : Base.{u}) (A : F.Artin)
    (X : F.Characters D) (Q : F.Aux → D.Profile), SphericalPrescription P r t A X Q

section Separation

private theorem angular_injective {m n : ℤ} (h : ∀ z, angularCharacter m z = angularCharacter n z) : m = n := by
  by_contra hne
  let : NeZero (m - n) := ⟨sub_ne_zero.mpr hne⟩
  obtain ⟨z, hz⟩ := (Circle.isQuotientCoveringMap_zpow (m - n)).surjective (-1)
  have he := h (Circle.toUnits z)
  change ((z : ℂ) / ‖(z : ℂ)‖) ^ m = ((z : ℂ) / ‖(z : ℂ)‖) ^ n at he
  simp only [Circle.norm_coe, Complex.ofReal_one, div_one] at he
  have h' : z ^ m = z ^ n := Circle.ext he
  change z ^ (m - n) = -1 at hz
  rw [zpow_sub, h', mul_inv_cancel] at hz
  have hh := congrArg (fun w : Circle => (w : ℂ)) hz
  norm_num at hh

/-- Rank-one conjugacy cannot identify distinct weights. -/
private theorem weight_eq {F : Base.{u}} (A : F.Artin) (v : InfinitePlace F.K)
    (χ ψ : F.Hecke) (m n : ℤ)
    (hχ : ∀ z, χ.eval (F.archIn v z) = angularCharacter m z)
    (hψ : ∀ z, ψ.eval (F.archIn v z) = angularCharacter n z)
    (he : (A.real v).L.loc 1 χ.label = (A.real v).L.loc 1 ψ.label) : m = n := by
  obtain ⟨φ, hφ, _, eφ⟩ := (A.real v).L.formula χ
  obtain ⟨ρ, hρ, _, eρ⟩ := (A.real v).L.formula ψ
  obtain ⟨g, hg⟩ := Quotient.exact (hφ.trans (he.trans hρ.symm))
  apply angular_injective
  intro z
  have hc : g * φ.val z = ρ.val z * g := hg z
  have hdet := congrArg Matrix.GeneralLinearGroup.det hc
  rw [map_mul, map_mul, mul_comm _ (Matrix.GeneralLinearGroup.det g), mul_left_cancel_iff] at hdet
  have heq := congrArg Units.val hdet
  change (φ.val z).val.det = (ρ.val z).val.det at heq
  rw [Matrix.det_fin_one, Matrix.det_fin_one, eφ, eρ] at heq
  exact (hχ z).symm.trans (heq.trans (hψ z))

/-- The full twisted weight vector is multiplicity free even at the distinguished place.
Within a block this is discreteness, and the two blocks have opposite parities. -/
theorem Datum.Profile.injective_weight {D : Datum} (p : D.Profile) :
    Function.Injective p.weight := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have hs : D.η b = D.η c := (p.weight_sign ⟨b,i⟩).symm.trans
    ((congrArg (fun n : ℤ => (-1 : ℂ) ^ n) h).trans (p.weight_sign ⟨c,j⟩))
  have hop : D.η false ≠ D.η true := by
    have hz : D.η true ≠ 0 := by
      unfold Datum.η
      rcases D.sign true with hκ | hκ <;> rw [hκ] <;> exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
    intro he
    have e : D.η true = -D.η true := he.symm.trans D.opposite
    have hm : (2 : ℂ) * D.η true = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp e
    exact mul_ne_zero (by norm_num) hz hm
  have hbc : b = c := by cases b <;> cases c <;> simp_all
  subst c
  exact congrArg (Sigma.mk b) (p.discrete b (add_right_cancel h))

/-- The localization of the embedded standard sum has no repeated constituent. -/
theorem Base.Characters.Realized.realNodup {D : Datum} {F : Base.{u}} {A : F.Artin}
    {X : F.Characters D} {p : InfinitePlace F.K → D.Profile} (h : X.Realized A p)
    (v : InfinitePlace F.K) : (localize (A.real v).L.loc X.sum).Nodup := by
  obtain ⟨r, hr⟩ := h.matchesProfile.2.1
  have hinj : Function.Injective (fun i : D.Index => (A.real v).L.loc 1 (X.μ i).label) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hw := weight_eq A v _ _ _ _ ((hr ⟨b,i⟩).2.1 v) ((hr ⟨c,j⟩).2.1 v) he
    have hij := (p v).injective_weight hw
    exact (Equiv.sigmaCongrRight (fun b => r v b)).injective hij
  unfold localize Base.Characters.sum
  rw [Multiset.map_map]
  apply Multiset.Nodup.map _ Finset.univ.nodup
  intro i j hij
  exact hinj (by simpa [Base.Hecke.block] using hij)

end Separation

namespace SphericalPrescription

variable {D : Datum} {P : D.Profile} {r t : ℕ} {F : Base.{u}} {A : F.Artin}
  {X : F.Characters D} {Q : F.Aux → D.Profile}

theorem unramified (h : SphericalPrescription P r t A X Q) :
    ∀ v, Unramified F.K F.E v := fun v => F.outside v (by simp [h.empty])

theorem even (h : SphericalPrescription P r t A X Q) : Even (Module.finrank ℚ F.K) :=
  evenDegreeOfUnramified F.K F.E h.unramified

theorem upstairs (h : SphericalPrescription P r t A X Q) : F.T = ∅ := by
  ext w
  rw [F.retained, h.empty]
  simp

theorem spherical (h : SphericalPrescription P r t A X Q) (w : Prime F.E) :
    (∀ b, (X.χ b).Spherical w) ∧ ∀ i, (X.μ i).Spherical w := by
  obtain ⟨hχ, ⟨_, hμ⟩, _⟩ := h.realized.matchesProfile
  have hw : w ∉ F.T := by simp [h.upstairs]
  exact ⟨fun b => (hχ b).2.2.1 w hw, fun i => (hμ i).2.2.1 w hw⟩

/-- Recover both gap bounds in the global labelling, evaluating the standard
lines by dividing out the embedding character of their block. -/
theorem auxiliaryGap (h : SphericalPrescription P r t A X Q) (a : F.Aux) :
    ∃ m : D.Index → ℤ,
      (∀ i z, (X.μ i).eval (F.archIn a z) / (X.χ i.1).eval (F.archIn a z) =
        angularCharacter (m i) z ∧
        (X.μ i).eval (F.archIn a z) = angularCharacter (m i + (Q a).e i.1) z) ∧
      (∀ b (i j : Fin (D.n b)), i ≠ j →
        2 * (t : ℤ) < |m ⟨b,i⟩ - m ⟨b,j⟩|) ∧
      ∀ i j, i ≠ j →
        2 * (t : ℤ) < |(m i + (Q a).e i.1) - (m j + (Q a).e j.1)| := by
  obtain ⟨hχ, ⟨ρ, hμ⟩, _⟩ := h.realized.matchesProfile
  have hp : F.profileAt P Q a = Q a := dite_eq_right a.property
  let m (i : D.Index) := (Q a).m i.1 (ρ a i.1 i.2)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i z
    have he := (hχ i.1).2.1 a z
    have hw := (hμ i).2.1 a z
    simp only [hp] at he hw
    change (X.μ i).eval (F.archIn a z) = angularCharacter (m i + (Q a).e i.1) z at hw
    refine ⟨?_, hw⟩
    rw [hw, he]
    have hz : (z : ℂ) / ‖(z : ℂ)‖ ≠ 0 :=
      div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
    unfold angularCharacter
    rw [← zpow_sub₀ hz, add_sub_cancel_right]
  · intro b i j hij
    exact (h.gap a).1 b _ _ ((ρ a b).injective.ne hij)
  · intro i j hij
    let e : D.Index ≃ D.Index := Equiv.sigmaCongrRight (fun b => ρ a b)
    exact (h.gap a).2 (e i) (e j) (e.injective.ne hij)

/-- Untwisted central characters on the integral rational centre, including `u₀`. -/
theorem central (h : SphericalPrescription P r t A X Q) (b : Bool) (y : F.Eˣ)
    (hy : F.IntegralAway ∅ (y / Units.mapEquiv F.σ.toMulEquiv y)) :
    (∏ v, ∏ i, angularCharacter ((F.profileAt P Q v).m b i) (F.archValue v y)) = 1 := by
  have e := h.realized.matchesProfile.2.2 b y (by rw [h.upstairs]; exact hy)
  simpa only [h.upstairs, Finset.prod_empty, mul_one] using e

/-- The product on the given tests has already discarded the spherical finite places.
Each auxiliary equality and each required nonvanishing is supplied separately. -/
theorem compare (h : SphericalPrescription P r t A X Q)
    (f : LocalFormFamily F.Aux ↥F.S) (c : ℂ) (hp : f.ProductIdentity)
    (hd : f.distinguished.twisted = c • f.distinguished.stable)
    (ha : ∀ a, (f.auxiliary a).twisted = (f.auxiliary a).stable)
    (nd : f.distinguished.HasNonzeroTest) (na : ∀ a, (f.auxiliary a).HasNonzeroTest) :
    c = 1 ∧ f.RealFormsAgree := by
  have hs (s : ↥F.S) : False := by simpa [h.empty] using s.property
  have hc := localFormProduct f c 1 hp ⟨hd, fun a => by rw [ha, one_smul],
    fun s => (hs s).elim, nd, na, fun s => (hs s).elim⟩
  rw [one_pow, mul_one] at hc
  exact ⟨hc, by rw [hd, hc, one_smul], ha⟩

end SphericalPrescription

end Langlands.Endoscopy.Real.Unitary
