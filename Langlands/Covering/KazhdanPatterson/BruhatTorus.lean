import Langlands.Covering.KazhdanPatterson.BruhatCocycle
import Langlands.Covering.KazhdanPatterson.DiagonalCorootPairing
import Langlands.Covering.KazhdanPatterson.MonomialLift
import Mathlib.GroupTheory.Commutator.Basic

/-! # The torus restriction of the Bruhat factor cocycle -/

namespace Langlands.GroupExtensionPushout.Section

attribute [local instance] trivialCoefficientAction

open NormalizedTwoCocycle.Extension (inl sectionMap)

universe u v

variable {G A : Type u} {W : Type v} [Group G] [CommGroup A] [Group W]
  {q : W →* G} (s : Section q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W)

/-- The homomorphism to the pushout in the coordinates of a central section. -/
noncomputable def centralPushoutHom : W →* (s.centralCocycle ρ hq).Extension :=
  s.toMonoidHom ρ fun x k => by
    change ρ (conjugateKernel q x k) = ρ k
    congr 1
    apply Subtype.ext
    change x * (k : W) * x⁻¹ = k
    rw [Subgroup.mem_center_iff.mp (hq k.property) x, mul_inv_cancel_right]

@[simp]
theorem centralPushoutHom_kernel (k : q.ker) :
    s.centralPushoutHom ρ hq k = inl (s.centralCocycle ρ hq) (ρ k) :=
  s.toMonoidHom_kernel ρ _ k

@[simp]
theorem centralPushoutHom_section (g : G) :
    s.centralPushoutHom ρ hq (s g) = sectionMap (s.centralCocycle ρ hq) g := by
  apply NormalizedTwoCocycle.Extension.ext
  · have hk : s.kernelPart (s g) = 1 := by
      apply Subtype.ext
      simp [kernelPart]
    change ρ (s.kernelPart (s g)) = 1
    rw [hk]
    exact ρ.map_one
  · exact s.map_apply g

end Langlands.GroupExtensionPushout.Section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (inl sectionMap inl_injective sectionMap_mul)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped commutatorElement BigOperators

attribute [local instance] trivialCoefficientAction

universe u v

variable {r : ℕ} {F A : Type u} {W : Type v} [Field F] [CommGroup A] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}

namespace MonomialLiftData

variable (L : MonomialLiftData q)

/-- The commutator of lifts of two simple coroots is a point of the kernel of `q`, because the
projected coroots commute. No centrality of the kernel is assumed in this definition. -/
def simpleCorootCommutator (i j : Fin r) (x y : Fˣ) : q.ker :=
  ⟨⁅L.simpleCoroot i x, L.simpleCoroot j y⁆, by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement, L.simpleCoroot_projects, L.simpleCoroot_projects]
    let c := (slDiagonalTorus r F).subtype.comp (slDiagonalCorootEquiv r F).toMonoidHom
    change ⁅c (Pi.mulSingle i x), c (Pi.mulSingle j y)⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.all _ _).map c).eq⟩

/-- The same-coroot and increasing-pair relations after applying the kernel symbol. -/
structure CorootSymbolRelations (ρ : q.ker →* A) (b : Fˣ →* Fˣ →* A) : Prop where
  diagonal : ∀ i x y, ρ (L.simpleCorootDefect i x y) = b x y
  crossing : ∀ (i j : Fin r), i < j → ∀ x y, ρ (L.simpleCorootCommutator i j x y) =
    if (i : ℕ) + 1 = j then (b x y)⁻¹ else 1

variable (s : Section q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W)
  (b : Fˣ →* Fˣ →* A) (laws : L.CorootSymbolRelations ρ b)

local notation "push" => s.centralPushoutHom ρ hq
local notation "coeff" => inl (s.centralCocycle ρ hq)

private theorem commute_coeff (a : A) (w : (s.centralCocycle ρ hq).Extension) :
    Commute (coeff a) w :=
  (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) w).symm

private theorem selfSymbol_mul (skew : ∀ x y, b x y * b y x = 1) (x y : Fˣ) :
    b (x * y) (x * y) = b x x * b y y := by
  simp only [map_mul, MonoidHom.mul_apply]
  calc
    _ = (b x x * b y y) * (b x y * b y x) := by ac_rfl
    _ = _ := by rw [skew, mul_one]

include laws

private theorem push_simpleCoroot_mul (i : Fin r) (x y : Fˣ) :
    push (L.simpleCoroot i x) * push (L.simpleCoroot i y) =
      coeff (b x y) * push (L.simpleCoroot i (x * y)) := by
  rw [← map_mul]
  have hk : (L.simpleCorootDefect i x y).val * L.simpleCoroot i (x * y) =
      L.simpleCoroot i x * L.simpleCoroot i y := by
    change (L.simpleCoroot i x * L.simpleCoroot i y * (L.simpleCoroot i (x * y))⁻¹) *
      L.simpleCoroot i (x * y) = _
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [← hk, map_mul, s.centralPushoutHom_kernel, laws.diagonal]

private theorem push_simpleCoroot_crossing {i j : Fin r} (hij : i < j) (x y : Fˣ) :
    push (L.simpleCoroot i x) * push (L.simpleCoroot j y) =
      coeff (if (i : ℕ) + 1 = j then (b x y)⁻¹ else 1) *
        push (L.simpleCoroot j y) * push (L.simpleCoroot i x) := by
  rw [← map_mul]
  have hk : (L.simpleCorootCommutator i j x y).val * L.simpleCoroot j y * L.simpleCoroot i x =
      L.simpleCoroot i x * L.simpleCoroot j y := by
    change ⁅L.simpleCoroot i x, L.simpleCoroot j y⁆ * L.simpleCoroot j y * L.simpleCoroot i x = _
    rw [commutatorElement_def]
    group
  rw [← hk, map_mul, map_mul, s.centralPushoutHom_kernel, laws.crossing _ _ hij]

private theorem push_correctedCoroot (i : Fin r) (x : Fˣ) :
    push (L.correctedCorootLift i x) = push (L.simpleCoroot i x) * coeff (b x x) := by
  rw [correctedCorootLift, map_mul, s.centralPushoutHom_kernel, laws.diagonal]

private theorem push_correctedCoroot_mul (skew : ∀ x y, b x y * b y x = 1)
    (i : Fin r) (x y : Fˣ) :
    push (L.correctedCorootLift i x) * push (L.correctedCorootLift i y) =
      coeff (b x y) * push (L.correctedCorootLift i (x * y)) := by
  simp only [L.push_correctedCoroot s ρ hq b laws]
  rw [(commute_coeff s ρ hq _ _).mul_mul_mul_comm,
    L.push_simpleCoroot_mul s ρ hq b laws, ← map_mul, ← selfSymbol_mul b skew, mul_assoc]

private theorem push_correctedCoroot_crossing {i j : Fin r} (hij : i < j) (x y : Fˣ) :
    push (L.correctedCorootLift i x) * push (L.correctedCorootLift j y) =
      coeff (if (i : ℕ) + 1 = j then (b x y)⁻¹ else 1) *
        push (L.correctedCorootLift j y) * push (L.correctedCorootLift i x) := by
  let hi := push (L.simpleCoroot i x)
  let hj := push (L.simpleCoroot j y)
  let a := coeff (b x x)
  let d := coeff (b y y)
  let k := coeff (if (i : ℕ) + 1 = j then (b x y)⁻¹ else 1)
  have hraw : hi * hj = k * hj * hi := L.push_simpleCoroot_crossing s ρ hq b laws hij x y
  simp only [L.push_correctedCoroot s ρ hq b laws]
  change hi * a * (hj * d) = k * (hj * d) * (hi * a)
  calc
    _ = hi * hj * (a * d) := (commute_coeff s ρ hq (b x x) hj).mul_mul_mul_comm hi d
    _ = (k * hj * hi) * (d * a) := by rw [hraw, (commute_coeff s ρ hq (b x x) d).eq]
    _ = _ := by
      rw [mul_assoc k hj hi, mul_assoc k (hj * hi), mul_assoc k (hj * d),
        (commute_coeff s ρ hq (b y y) hi).mul_mul_mul_comm hj a]

theorem pushedCorootProduct_mul (skew : ∀ x y, b x y * b y x = 1) (x y : Fin r → Fˣ) :
    orderedCorootProduct (fun i a => push (L.correctedCorootLift i a)) x *
        orderedCorootProduct (fun i a => push (L.correctedCorootLift i a)) y =
      coeff (corootProductFactor (fun a a' => b a a') x y) *
        orderedCorootProduct (fun i a => push (L.correctedCorootLift i a)) (x * y) := by
  apply orderedCorootProduct_mul _ (commute_coeff s ρ hq)
  · exact L.push_correctedCoroot_mul s ρ hq b laws skew
  · intro i j hij a a'
    have hij' : i < j := by omega
    simpa only [ite_eq_left hij] using L.push_correctedCoroot_crossing s ρ hq b laws hij' a a'
  · intro i j hij a a'
    have hij' : i < j := by omega
    have he : ¬ (i : ℕ) + 1 = j := by omega
    change push (L.correctedCorootLift i a) * push (L.correctedCorootLift j a') =
      push (L.correctedCorootLift j a') * push (L.correctedCorootLift i a)
    simpa only [ite_eq_right he, map_one, one_mul] using
      L.push_correctedCoroot_crossing s ρ hq b laws hij' a a'

end MonomialLiftData

namespace BruhatLiftData

variable (L : BruhatLiftData q) (M : MonomialLiftData q) (hM : L.monomial = M.monomialLift)
include hM

theorem sectionMap_slDiagonalMatrix (t : detOneDiagonal r Fˣ) :
    L.sectionMap (slDiagonalMatrix r F t) =
      orderedCorootProduct M.correctedCorootLift (simpleCorootCoordinates r Fˣ t) := by
  let a := simpleCorootCoordinates r Fˣ t
  let d := slDiagonalCorootEquiv r F a
  let m := slMonomialWeylEquiv (d, 1)
  have hm : m.val = slDiagonalMatrix r F t := by
    rw [slMonomialWeylEquiv_apply_val, weylMatrix_one, mul_one]
    change slDiagonalMatrix r F ((simpleCorootCoordinates r Fˣ).symm a) = _
    rw [MulEquiv.symm_apply_apply]
  rw [← hm, L.sectionMap_monomial, hM, MonomialLiftData.monomialLift]
  change M.torusLift (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (d, 1))).1 *
      M.weylLift (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (d, 1))).2 = _
  rw [Equiv.symm_apply_apply, M.weylLift_one, mul_one]
  change orderedCorootProduct M.correctedCorootLift ((slDiagonalCorootEquiv r F).symm d) = _
  rw [MulEquiv.symm_apply_apply]

variable (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W)

theorem factorCocycle_slDiagonalMatrix (b : Fˣ →* Fˣ →* A)
    (laws : M.CorootSymbolRelations ρ b) (skew : ∀ x y, b x y * b y x = 1)
    (t u : detOneDiagonal r Fˣ) :
    L.factorCocycle ρ hq (slDiagonalMatrix r F t, slDiagonalMatrix r F u) =
      corootProductFactor (fun x y => b x y) (simpleCorootCoordinates r Fˣ t)
        (simpleCorootCoordinates r Fˣ u) := by
  let σ := L.sectionMap.centralCocycle ρ hq
  let push : W →* σ.Extension := L.sectionMap.centralPushoutHom ρ hq
  let f (i : Fin r) (a : Fˣ) := push (M.correctedCorootLift i a)
  let x := simpleCorootCoordinates r Fˣ t
  let y := simpleCorootCoordinates r Fˣ u
  let C := corootProductFactor (fun a b' => b a b') x y
  have hdiag (z : detOneDiagonal r Fˣ) :
      orderedCorootProduct f (simpleCorootCoordinates r Fˣ z) =
        NormalizedTwoCocycle.Extension.sectionMap σ (slDiagonalMatrix r F z) := by
    let coroot (i : Fin r) := M.correctedCorootLift i (simpleCorootCoordinates r Fˣ z i)
    change (List.ofFn (push ∘ coroot)).reverse.prod = _
    rw [← List.map_ofFn, ← List.map_reverse, ← map_list_prod]
    change push (orderedCorootProduct M.correctedCorootLift (simpleCorootCoordinates r Fˣ z)) = _
    rw [← L.sectionMap_slDiagonalMatrix M hM, L.sectionMap.centralPushoutHom_section]
  have hm : orderedCorootProduct f x * orderedCorootProduct f y =
      inl σ C * orderedCorootProduct f (x * y) :=
    M.pushedCorootProduct_mul L.sectionMap ρ hq b laws skew x y
  have hxy : x * y = simpleCorootCoordinates r Fˣ (t * u) := (map_mul _ _ _).symm
  rw [hdiag t, hdiag u, hxy, hdiag, map_mul, sectionMap_mul] at hm
  exact inl_injective σ (mul_right_cancel hm)

/-- The determinant-twisted Bruhat cocycle restricts to the Kazhdan–Patterson torus pairing. -/
theorem twistedSectionCocycle_diagonal (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (laws : M.CorootSymbolRelations ρ H⁻¹) (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1)
    (t u : Fin r → Fˣ) :
    twistedSectionCocycle L.sectionMap ρ hq H (c + 1) (diagonalUnits t, diagonalUnits u) =
      torusPairing H c t u := by
  change L.factorCocycle ρ hq (determinantEmbedding (diagonalUnits t),
    determinantEmbedding (diagonalUnits u)) * determinantTwist H (c + 1)
      (diagonalUnits t, diagonalUnits u) = _
  rw [determinantEmbedding_diagonalUnits, determinantEmbedding_diagonalUnits,
    L.factorCocycle_slDiagonalMatrix M hM ρ hq H⁻¹ laws skew]
  have hcoroot (z : Fin r → Fˣ) :
      simpleCorootCoordinates r Fˣ (determinantOneDiagonalEmbedding z) =
        fun i => Fin.partialProd z i.succ :=
    funext (simpleCorootCoordinates_determinantOneDiagonalEmbedding z)
  rw [hcoroot t, hcoroot u, corootProductFactor_inverseSymbol]
  simp only [determinantTwist_apply, determinant_diagonalUnits, torusPairing_apply,
    diagonalDeterminant_apply]
  rw [mul_assoc, ← zpow_add, show (-1 : ℤ) + (c + 1) = c by omega]

end BruhatLiftData

end Langlands.KazhdanPatterson
