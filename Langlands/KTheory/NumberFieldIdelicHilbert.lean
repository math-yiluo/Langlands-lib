import Langlands.KTheory.NumberFieldHilbertSteinberg
import Langlands.GaloisCohomology.Field.KummerSequence
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace

/-! # The Hilbert pairing of number-field idèles

The product of the arithmetic Hilbert symbols at all places gives a pairing on the
idèle group. The pairing descends to idèles modulo `n`-th powers and is trivial on pairs
of principal classes by Hilbert reciprocity. This is the pairing on `𝔸ˣ/𝔸ˣⁿ` used by
Gan–Gao in §13.2 of *The Langlands–Weissman program for Brylinski–Deligne extensions*.
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain Filter GlobalClassFieldTheory.Reciprocity
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open scoped NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The component of an idèle in the completion used by the local Hilbert symbol. -/
def idelePlaceComponent : ∀ v : NumberFieldPlace K, IdeleGroup K →* (placeCompletion K v)ˣ
  | .inl v => (finitePlaceLocalArtinInputMonoidHom v).comp (IdeleGroup.finiteComponent v)
  | .inr w => IdeleGroup.infiniteComponent w

/-- The comparison of finite-place completions carries integral units to local units. -/
theorem localArtinInput_mem_finitePlaceUnits (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) (hx : x ∈ (v.adicCompletionIntegers K).units) :
    finitePlaceLocalArtinInputMonoidHom v x ∈ finitePlaceUnits v := by
  rw [mem_finitePlaceUnits_iff]
  let e := finitePlaceCompletionUnitsContinuousMulEquiv v
  have he (y : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      ‖((e y : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
        ‖(y : (HeightOneSpectrum.adicAbv K v).Completion)‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) y
  have hx₁ := norm_le_one_of_mem_adicCompletionIntegers v hx.1
  have hx₂ := norm_le_one_of_mem_adicCompletionIntegers v hx.2
  change ‖((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ ≤ 1 at hx₂
  rw [Units.val_inv_eq_inv_val, norm_inv] at hx₂
  have hxnorm : ‖(x : v.adicCompletion K)‖ = 1 :=
    le_antisymm hx₁ ((inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)).mp hx₂)
  change ‖((e.symm x : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    (HeightOneSpectrum.adicAbv K v).Completion)‖ = 1
  rw [← he, e.apply_symm_apply, hxnorm]

/-- At almost all places the component of an idèle is a local unit. -/
theorem eventually_idelePlaceComponent_mem_placeUnits (a : IdeleGroup K) :
    ∀ᶠ v : NumberFieldPlace K in cofinite, idelePlaceComponent v a ∈ placeUnits K v := by
  rw [eventually_cofinite]
  refine ((eventually_cofinite.mp (FiniteIdeleGroup.eventually_mem_localUnits a.2)).image
    Sum.inl).subset ?_
  rintro (v | w) hv
  · exact ⟨v, fun h => hv (localArtinInput_mem_finitePlaceUnits v (a.2 v) h), rfl⟩
  · exact (hv (Subgroup.mem_top _)).elim

/-- The components of a principal idèle are the images of its defining unit. -/
@[simp] theorem idelePlaceComponent_principalIdele (v : NumberFieldPlace K) (a : Kˣ) :
    idelePlaceComponent v (IdeleGroup.principalIdele K a) =
      Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a := by
  rcases v with v | w
  · change finitePlaceLocalArtinInput v
      (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)) =
      Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a
    rw [← finitePlaceLocalArtinInput_units_map_algebraMap v a]
    congr 1
  · apply Units.ext
    exact IdeleGroup.infiniteComponent_principalIdele a w

/-- Insert an element of `Kᵥˣ` at its place and use one at every other place. -/
def singlePlaceIdele : ∀ v : NumberFieldPlace K, (placeCompletion K v)ˣ →* IdeleGroup K
  | .inl v => (IdeleGroup.finitePlaceIdele v).comp
      (finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom
  | .inr w => IdeleGroup.infinitePlaceIdele w

@[simp] theorem idelePlaceComponent_singlePlaceIdele_same (v : NumberFieldPlace K)
    (x : (placeCompletion K v)ˣ) :
    idelePlaceComponent v (singlePlaceIdele v x) = x := by
  rcases v with v | w
  · change finitePlaceLocalArtinInputMonoidHom v
      (IdeleGroup.finiteComponent v
        (IdeleGroup.finitePlaceIdele v (finitePlaceCompletionUnitsContinuousMulEquiv v x))) = x
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
    exact (finitePlaceCompletionUnitsContinuousMulEquiv v).symm_apply_apply x
  · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_same w x

theorem idelePlaceComponent_singlePlaceIdele_of_ne {v w : NumberFieldPlace K} (h : w ≠ v)
    (x : (placeCompletion K v)ˣ) :
    idelePlaceComponent w (singlePlaceIdele v x) = 1 := by
  rcases v with v | v <;> rcases w with w | w
  · have hw : w ≠ v := fun h' => h (congrArg Sum.inl h')
    change finitePlaceLocalArtinInputMonoidHom w
      (IdeleGroup.finiteComponent w
        (IdeleGroup.finitePlaceIdele v (finitePlaceCompletionUnitsContinuousMulEquiv v x))) = 1
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ hw, map_one]
  · exact IdeleGroup.finitePlaceIdele_infiniteComponent v w _
  · change v.Completionˣ at x
    change finitePlaceLocalArtinInputMonoidHom w
      (IdeleGroup.finiteComponent w (IdeleGroup.infinitePlaceIdele v x)) = 1
    rw [IdeleGroup.infinitePlaceIdele_finiteComponent v w x, map_one]
  · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne v w x
      (fun h' => h (congrArg Sum.inr h'))

variable {n : ℕ}

variable (K n) in
/-- The quotient `𝔸ˣ/𝔸ˣⁿ` of the idèle group of a number field. -/
abbrev IdelesModPow : Type _ :=
  IdeleGroup K ⧸ (powMonoidHom (α := IdeleGroup K) n).range

private theorem powRange_le_comap {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) :
    (powMonoidHom (α := G) n).range ≤
      ((powMonoidHom (α := H) n).range).comap f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (map_pow f x n).symm⟩

/-- The principal idèle homomorphism on classes modulo `n`-th powers. -/
def principalIdeleModPow : UnitsModPow K n →* IdelesModPow K n :=
  QuotientGroup.map (unitsPow K n) _ (IdeleGroup.principalIdele K)
    (powRange_le_comap (IdeleGroup.principalIdele K))

@[simp] theorem principalIdeleModPow_mk (a : Kˣ) :
    principalIdeleModPow (a : UnitsModPow K n) =
      (IdeleGroup.principalIdele K a : IdelesModPow K n) :=
  rfl

/-- The single-place inclusion on classes modulo `n`-th powers. -/
def singlePlaceIdeleModPow (v : NumberFieldPlace K) :
    UnitsModPow (placeCompletion K v) n →* IdelesModPow K n :=
  QuotientGroup.map (unitsPow (placeCompletion K v) n) _ (singlePlaceIdele v)
    (powRange_le_comap (singlePlaceIdele v))

@[simp] theorem singlePlaceIdeleModPow_mk (v : NumberFieldPlace K) (x : (placeCompletion K v)ˣ) :
    singlePlaceIdeleModPow v (x : UnitsModPow (placeCompletion K v) n) =
      (singlePlaceIdele v x : IdelesModPow K n) :=
  rfl

/-- One component of an idèle class modulo `n`-th powers. -/
def idelePlaceComponentModPow (v : NumberFieldPlace K) :
    IdelesModPow K n →* UnitsModPow (placeCompletion K v) n :=
  QuotientGroup.map _ (unitsPow (placeCompletion K v) n) (idelePlaceComponent v)
    (powRange_le_comap (idelePlaceComponent v))

@[simp] theorem idelePlaceComponentModPow_mk (v : NumberFieldPlace K) (a : IdeleGroup K) :
    idelePlaceComponentModPow v (a : IdelesModPow K n) =
      (idelePlaceComponent v a : UnitsModPow (placeCompletion K v) n) :=
  rfl

/-- The map from field units to completion units on classes modulo powers. -/
def principalPlaceModPow (v : NumberFieldPlace K) :
    UnitsModPow K n →* UnitsModPow (placeCompletion K v) n :=
  (idelePlaceComponentModPow v).comp principalIdeleModPow

@[simp] theorem principalPlaceModPow_mk (v : NumberFieldPlace K) (a : Kˣ) :
    principalPlaceModPow v (a : UnitsModPow K n) =
      (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a :
        UnitsModPow (placeCompletion K v) n) :=
  congrArg (QuotientGroup.mk' _) (idelePlaceComponent_principalIdele v a)

@[simp] theorem idelePlaceComponentModPow_singlePlace (v : NumberFieldPlace K)
    (x : UnitsModPow (placeCompletion K v) n) :
    idelePlaceComponentModPow v (singlePlaceIdeleModPow v x) = x := by
  induction x using QuotientGroup.induction_on with | _ x
  exact congrArg (QuotientGroup.mk' _) (idelePlaceComponent_singlePlaceIdele_same v x)

/-- The principal image is normal in the abelian group of idèle power classes. -/
instance principalIdeleModPow_range_normal :
    (principalIdeleModPow (K := K) (n := n)).range.Normal := by
  let _ : IsMulCommutative (IdelesModPow K n) := ⟨⟨fun a b => mul_comm a b⟩⟩
  infer_instance

/-- The subgroup of powers in the idèle class group is normal. -/
instance ideleClassPowRange_normal :
    (powMonoidHom (α := _root_.IdeleClassGroup K) n).range.Normal := by
  let _ : IsMulCommutative (_root_.IdeleClassGroup K) := ⟨⟨fun a b => mul_comm a b⟩⟩
  infer_instance

variable (K n) in
/-- The quotient of `𝔸ˣ/𝔸ˣⁿ` by the image of the principal idèles. -/
abbrev IdelesModPrincipalPow : Type _ :=
  IdelesModPow K n ⧸ (principalIdeleModPow (K := K) (n := n)).range

/-- The principal-image quotient carries the quotient commutative group structure. -/
instance idelesModPrincipalPowCommGroup : CommGroup (IdelesModPrincipalPow K n) :=
  @QuotientGroup.Quotient.commGroup (IdelesModPow K n)
    (QuotientGroup.Quotient.commGroup (powMonoidHom (α := IdeleGroup K) n).range)
    (principalIdeleModPow (K := K) (n := n)).range

private theorem principalImage_eq_map :
    (principalIdeleModPow (K := K) (n := n)).range =
      (IdeleGroup.principalSubgroup K).map
        (QuotientGroup.mk' (powMonoidHom (α := IdeleGroup K) n).range) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    induction a using QuotientGroup.induction_on with | _ a
    exact ⟨IdeleGroup.principalIdele K a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨(a : UnitsModPow K n), rfl⟩

private theorem map_powRange {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (hf : Function.Surjective f) :
    (powMonoidHom (α := G) n).range.map f = (powMonoidHom (α := H) n).range := by
  have h : f.comp (powMonoidHom n) = (powMonoidHom n).comp f :=
    MonoidHom.ext fun a => map_pow f a n
  rw [MonoidHom.map_range, h, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, Subgroup.map_top]

/-- The idèle class group modulo `n`-th powers is isomorphic to `𝔸ˣ/𝔸ˣⁿ`
modulo the image of the principal idèles. -/
def ideleClassModPowEquiv :
    (_root_.IdeleClassGroup K ⧸ (powMonoidHom (α := _root_.IdeleClassGroup K) n).range) ≃*
      IdelesModPrincipalPow K n := by
  let P := IdeleGroup.principalSubgroup K
  let H := (powMonoidHom (α := IdeleGroup K) n).range
  have hP : (P ⊔ H).map (QuotientGroup.mk' P) =
      (powMonoidHom (α := _root_.IdeleClassGroup K) n).range := by
    have hP' : P.map (QuotientGroup.mk' P) = ⊥ :=
      (Subgroup.map_eq_bot_iff P).mpr (by rw [QuotientGroup.ker_mk'])
    rw [Subgroup.map_sup, hP', bot_sup_eq]
    exact map_powRange (G := IdeleGroup K) (H := _root_.IdeleClassGroup K)
      (n := n) (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
  have hH : (P ⊔ H).map (QuotientGroup.mk' H) =
      (principalIdeleModPow (K := K) (n := n)).range := by
    have hH' : H.map (QuotientGroup.mk' H) = ⊥ :=
      (Subgroup.map_eq_bot_iff H).mpr (by rw [QuotientGroup.ker_mk'])
    rw [Subgroup.map_sup, hH', sup_bot_eq]
    exact principalImage_eq_map.symm
  let classSide := (QuotientGroup.quotientMulEquivOfEq (G := _root_.IdeleClassGroup K) hP.symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient P (P ⊔ H) le_sup_left)
  let ideleSide := (QuotientGroup.quotientMulEquivOfEq (G := IdelesModPow K n) hH.symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient H (P ⊔ H) le_sup_right)
  exact classSide.trans ideleSide.symm

@[simp] theorem ideleClassModPowEquiv_mk (a : IdeleGroup K) :
    ideleClassModPowEquiv (n := n)
      ((a : _root_.IdeleClassGroup K) :
        _root_.IdeleClassGroup K ⧸ (powMonoidHom (α := _root_.IdeleClassGroup K) n).range) =
      QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
        (QuotientGroup.mk' (powMonoidHom (α := IdeleGroup K) n).range a) :=
  rfl

variable [NeZero n]

/-- The local Hilbert pairing with values transported to the roots of unity of `K`. -/
def placeHilbertPairing (hζ : (primitiveRoots n K).Nonempty) (v : NumberFieldPlace K) :
    (placeCompletion K v)ˣ →* (placeCompletion K v)ˣ →* rootsOfUnity n K :=
  let s := placeSteinbergSymbol hζ v
  MonoidHom.mk' (fun a => MonoidHom.mk' (s a) (s.map_mul_right a))
    (fun a b => MonoidHom.ext fun c => s.map_mul_left a b c)

/-- The local factor of the Hilbert pairing of two idèles. -/
def ideleHilbertFactor (hζ : (primitiveRoots n K).Nonempty) (a b : IdeleGroup K)
    (v : NumberFieldPlace K) : rootsOfUnity n K :=
  placeSteinbergSymbol hζ v (idelePlaceComponent v a) (idelePlaceComponent v b)

/-- The local factors of the pairing are one outside finitely many places. -/
theorem ideleHilbertFactor_hasFiniteMulSupport (hζ : (primitiveRoots n K).Nonempty)
    (a b : IdeleGroup K) : Function.HasFiniteMulSupport (ideleHilbertFactor hζ a b) := by
  apply (eventually_cofinite (p := fun v => ideleHilbertFactor hζ a b v = 1)).mp
  filter_upwards [eventually_placeSteinbergSymbol_units hζ,
    eventually_idelePlaceComponent_mem_placeUnits a,
    eventually_idelePlaceComponent_mem_placeUnits b] with v hv ha hb
  exact hv _ ha _ hb

/-- The idelic Hilbert pairing, the product of the arithmetic local Hilbert symbols. -/
def ideleHilbertPairing (hζ : (primitiveRoots n K).Nonempty) :
    IdeleGroup K →* IdeleGroup K →* rootsOfUnity n K :=
  MonoidHom.mk' (fun a =>
    MonoidHom.mk' (fun b => ∏ᶠ v, ideleHilbertFactor hζ a b v) (fun b c => by
      simpa only [ideleHilbertFactor, map_mul, SteinbergSymbol.map_mul_right] using
        finprod_mul_distrib (ideleHilbertFactor_hasFiniteMulSupport hζ a b)
          (ideleHilbertFactor_hasFiniteMulSupport hζ a c)))
    (fun a b => MonoidHom.ext fun c => by
      change (∏ᶠ v, ideleHilbertFactor hζ (a * b) c v) =
        (∏ᶠ v, ideleHilbertFactor hζ a c v) * ∏ᶠ v, ideleHilbertFactor hζ b c v
      simpa only [ideleHilbertFactor, map_mul, SteinbergSymbol.map_mul_left] using
        finprod_mul_distrib (ideleHilbertFactor_hasFiniteMulSupport hζ a c)
          (ideleHilbertFactor_hasFiniteMulSupport hζ b c))

@[simp] theorem ideleHilbertPairing_apply (hζ : (primitiveRoots n K).Nonempty)
    (a b : IdeleGroup K) : ideleHilbertPairing hζ a b = ∏ᶠ v, ideleHilbertFactor hζ a b v :=
  rfl

/-- The idelic pairing is skew-symmetric, since each factor is a Steinberg symbol. -/
theorem ideleHilbertPairing_swap (hζ : (primitiveRoots n K).Nonempty) (a b : IdeleGroup K) :
    ideleHilbertPairing hζ b a = (ideleHilbertPairing hζ a b)⁻¹ := by
  rw [ideleHilbertPairing_apply, ideleHilbertPairing_apply, ← finprod_inv_distrib]
  exact congrArg finprod (funext fun v => (placeSteinbergSymbol hζ v).swap _ _)

/-- Hilbert reciprocity says that the pairing on two principal idèles is trivial. -/
theorem ideleHilbertPairing_principalIdele (hζ : (primitiveRoots n K).Nonempty) (a b : Kˣ) :
    ideleHilbertPairing hζ (IdeleGroup.principalIdele K a) (IdeleGroup.principalIdele K b) = 1 := by
  simpa only [ideleHilbertPairing_apply, ideleHilbertFactor, idelePlaceComponent_principalIdele]
    using finprod_placeSteinbergSymbol hζ a b

/-- With the second idèle supported at one place, only that local factor contributes. -/
theorem ideleHilbertPairing_singlePlaceIdele (hζ : (primitiveRoots n K).Nonempty)
    (v : NumberFieldPlace K) (a : IdeleGroup K) (x : (placeCompletion K v)ˣ) :
    ideleHilbertPairing hζ a (singlePlaceIdele v x) =
      placeSteinbergSymbol hζ v (idelePlaceComponent v a) x := by
  rw [ideleHilbertPairing_apply, finprod_eq_single _ v]
  · simp only [ideleHilbertFactor, idelePlaceComponent_singlePlaceIdele_same]
  · intro w hw
    rw [ideleHilbertFactor, idelePlaceComponent_singlePlaceIdele_of_ne hw]
    exact (placeHilbertPairing hζ w (idelePlaceComponent w a)).map_one

private def quotientFirst {A G : Type*} [CommGroup A] [MulOneClass G]
    (h : A →* G →* rootsOfUnity n K) :
    (A ⧸ (powMonoidHom (α := A) n).range) →* G →* rootsOfUnity n K :=
  QuotientGroup.lift _ h <| by
    rintro _ ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change h (a ^ n) = 1
    rw [map_pow]
    ext1 b
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    exact Subtype.ext (h a b).property

/-- The local Hilbert pairing on power classes, with values in `μₙ(K)`. -/
def placeHilbertPairingModPow (hζ : (primitiveRoots n K).Nonempty) (v : NumberFieldPlace K) :
    UnitsModPow (placeCompletion K v) n →* UnitsModPow (placeCompletion K v) n →* rootsOfUnity n K :=
  (quotientFirst (quotientFirst (placeHilbertPairing hζ v)).flip).flip

@[simp] theorem placeHilbertPairingModPow_mk (hζ : (primitiveRoots n K).Nonempty)
    (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    placeHilbertPairingModPow hζ v (a : UnitsModPow (placeCompletion K v) n)
      (b : UnitsModPow (placeCompletion K v) n) = placeSteinbergSymbol hζ v a b :=
  rfl

/-- The idelic Hilbert pairing on `𝔸ˣ/𝔸ˣⁿ` in both variables. -/
def ideleHilbertPairingModPow (hζ : (primitiveRoots n K).Nonempty) :
    IdelesModPow K n →* IdelesModPow K n →* rootsOfUnity n K :=
  (quotientFirst (quotientFirst (ideleHilbertPairing hζ)).flip).flip

@[simp] theorem ideleHilbertPairingModPow_mk (hζ : (primitiveRoots n K).Nonempty)
    (a b : IdeleGroup K) :
    ideleHilbertPairingModPow hζ (a : IdelesModPow K n) (b : IdelesModPow K n) =
      ideleHilbertPairing hζ a b :=
  rfl

/-- Swapping two classes modulo powers inverts the value of the pairing. -/
theorem ideleHilbertPairingModPow_swap (hζ : (primitiveRoots n K).Nonempty) (a b : IdelesModPow K n) :
    ideleHilbertPairingModPow hζ b a = (ideleHilbertPairingModPow hζ a b)⁻¹ := by
  induction a using QuotientGroup.induction_on with | _ a
  induction b using QuotientGroup.induction_on with | _ b
  exact ideleHilbertPairing_swap hζ a b

/-- The pairing is trivial on pairs of classes in the principal image. -/
theorem ideleHilbertPairingModPow_trivial (hζ : (primitiveRoots n K).Nonempty)
    (a b : (principalIdeleModPow (K := K) (n := n)).range) :
    ideleHilbertPairingModPow hζ a.1 b.1 = 1 := by
  obtain ⟨a, a₀, rfl⟩ := a
  obtain ⟨b, b₀, rfl⟩ := b
  induction a₀ using QuotientGroup.induction_on with | _ a₀
  induction b₀ using QuotientGroup.induction_on with | _ b₀
  exact ideleHilbertPairing_principalIdele hζ a₀ b₀

/-- The pairing against a class supported at `v` is the local pairing at `v` on the
component classes. -/
theorem ideleHilbertPairingModPow_singlePlace (hζ : (primitiveRoots n K).Nonempty)
    (v : NumberFieldPlace K) (a : IdelesModPow K n) (x : UnitsModPow (placeCompletion K v) n) :
    ideleHilbertPairingModPow hζ a (singlePlaceIdeleModPow v x) =
      placeHilbertPairingModPow hζ v (idelePlaceComponentModPow v a) x := by
  induction a using QuotientGroup.induction_on with | _ a
  induction x using QuotientGroup.induction_on with | _ x
  exact ideleHilbertPairing_singlePlaceIdele hζ v a x

/-- Two classes inserted at a common place have their local Hilbert pairing. -/
@[simp] theorem ideleHilbertPairingModPow_singlePlace_singlePlace
    (hζ : (primitiveRoots n K).Nonempty) (v : NumberFieldPlace K)
    (a b : UnitsModPow (placeCompletion K v) n) :
    ideleHilbertPairingModPow hζ (singlePlaceIdeleModPow v a) (singlePlaceIdeleModPow v b) =
      placeHilbertPairingModPow hζ v a b := by
  rw [ideleHilbertPairingModPow_singlePlace, idelePlaceComponentModPow_singlePlace]

/-- A principal class paired against a single-place class gives the local symbol on
the image of the global power class and the given local class. -/
theorem ideleHilbertPairingModPow_principal_singlePlace (hζ : (primitiveRoots n K).Nonempty)
    (v : NumberFieldPlace K) (a : UnitsModPow K n) (b : UnitsModPow (placeCompletion K v) n) :
    ideleHilbertPairingModPow hζ (principalIdeleModPow a) (singlePlaceIdeleModPow v b) =
      placeHilbertPairingModPow hζ v (principalPlaceModPow v a) b :=
  ideleHilbertPairingModPow_singlePlace hζ v (principalIdeleModPow a) b

end Langlands.KTheory
