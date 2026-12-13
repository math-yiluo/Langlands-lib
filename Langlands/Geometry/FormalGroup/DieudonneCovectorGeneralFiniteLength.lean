import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebungRing
import Langlands.Geometry.FormalGroup.DieudonneCovectorCoordinateRecursion
import Langlands.Geometry.FormalGroup.DieudonneCovectorFiniteLength
import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement
import Langlands.GroupScheme.Rational.PTorsionHopfCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! # Finite length of the primitive covector module -/

noncomputable section

namespace Langlands.DieudonneCovectors

universe u v

open WittCovector.Full

private theorem finiteLength_of_ker_range {W S T : Type*} [Ring W]
    [AddCommGroup S] [Module W S] [AddCommGroup T] [Module W T] (f : S →ₗ[W] T)
    (hker : IsFiniteLength W (LinearMap.ker f)) (hrange : IsFiniteLength W (LinearMap.range f)) :
    IsFiniteLength W S := by
  have hq := f.quotKerEquivRange.symm.isFiniteLength hrange
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hker hq ⊢
  exact ⟨(isNoetherian_iff_submodule_quotient (LinearMap.ker f)).mpr ⟨hker.1, hq.1⟩,
    (isArtinian_iff_submodule_quotient (LinearMap.ker f)).mpr ⟨hker.2, hq.2⟩⟩

private theorem finiteLength_layer {W M T : Type*} [Ring W]
    [AddCommGroup M] [Module W M] [AddCommGroup T] [Module W T]
    (S U : Submodule W M) (f : S →ₗ[W] T)
    (h : ∀ x : S, f x = 0 → x.val ∈ U)
    (hu : IsFiniteLength W U) (ht : IsFiniteLength W T) : IsFiniteLength W S := by
  let i : LinearMap.ker f →ₗ[W] U :=
    (S.subtype.comp (LinearMap.ker f).subtype).codRestrict U (fun x => h x.val x.property)
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) he))
  exact finiteLength_of_ker_range f (hu.of_injective (f := i) hi)
    (ht.of_injective (f := (LinearMap.range f).subtype) (LinearMap.range f).subtype_injective)

section FullCovectors

open WittCovector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type v) [CommRing B] [CharP B p] [Algebra k B]

local notation "W" => WittVector p k
local notation "CW" => Full p B
local notation "F" => Full.frobenius (k := k) (p := p) (R := B)
local notation "V" => Full.verschiebung (k := k) (p := p) (R := B)

attribute [local instance] WittCovector.Full.residueModule

local instance constantCoeffSurj : RingHomSurjective (WittVector.constantCoeff : W →+* k) :=
  ⟨fun a => ⟨WittVector.mk p (fun _ => a), rfl⟩⟩

omit [CharP k p] [PerfectRing k p] [CharP B p] in
private theorem finiteLength_residue [Module.Finite k B] : IsFiniteLength W B := by
  let e : B →ₛₗ[(WittVector.constantCoeff : W →+* k)] B :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨(e.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance,
    (e.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance⟩

private def singleToFullVKernel : B →ₗ[W] LinearMap.ker V :=
  (Full.single p k B).codRestrict _ (fun b => by
    rw [LinearMap.mem_ker]
    apply Full.ext
    intro i
    rw [Full.verschiebung_coeff (k := k), Full.single_coeff, ite_eq_right (Nat.succ_ne_zero i),
      Full.coeff_zero])

private theorem single_eq_of_mem_fullVKernel (x : CW) (hx : V x = 0) :
    Full.single p k B (x.coeff 0) = x := by
  apply Full.ext
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Full.single_coeff, ite_eq_right (Nat.succ_ne_zero i)]
    exact (congrArg (fun z : CW => z.coeff i) hx).symm

private theorem finiteLength_fullVKernel [Module.Finite k B] : IsFiniteLength W (LinearMap.ker V) :=
  (finiteLength_residue p k B).of_surjective (f := singleToFullVKernel p k B)
    (fun x => ⟨x.val.coeff 0, Subtype.ext (single_eq_of_mem_fullVKernel p k B x.val x.property)⟩)

local instance inverseFrobeniusSurj :
    RingHomSurjective (WittVector.frobeniusEquiv p k).symm.toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).symm.surjective⟩

private theorem fullV_iterate_eq_zero_of_reduced [IsReduced B] (x : CW) (n : ℕ)
    (hx : (p : W) ^ n • x = 0) : (V^[n]) x = 0 := by
  have hinj : Function.Injective F := by
    intro x y he
    apply Full.ext
    intro i
    exact frobenius_inj B p (congrArg (fun z : CW => z.coeff i) he)
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    apply hinj
    rw [map_zero, map_smulₛₗ, map_pow, map_natCast, Full.frobenius_verschiebung,
      ← Nat.cast_smul_eq_nsmul W p x, smul_smul, ← pow_succ]
    exact hx

private theorem finiteLength_of_reduced_full_torsion [Module.Finite k B] [IsReduced B]
    (P : Submodule W CW) (n : ℕ) (h : ∀ x ∈ P, (p : W) ^ n • x = 0) :
    IsFiniteLength W P := by
  let f := P.subtype.codRestrict (kernelFiltration V n) (fun x =>
    (mem_kernelFiltration_iff V n x.val).mpr
      (fullV_iterate_eq_zero_of_reduced p k B x.val n (h x.val x.property)))
  exact (finiteLength_kernelFiltration V (finiteLength_fullVKernel p k B) n).of_injective (f := f)
    (fun _ _ he => Subtype.ext (congrArg (fun z : kernelFiltration V n => z.val) he))

end FullCovectors

section Nilradical

open WittCovector

variable (p : ℕ) [Fact p.Prime] (k A : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable [CommRing A] [Bialgebra k A] [CharP A p]
variable [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "W" => WittVector p k
local notation "M" => primitives p k A
local notation "N" => nilradical A

private local instance nilradicalPowQuotientCharP (n : ℕ) : CharP (A ⧸ N ^ (n + 1)) p := by
  let : Nontrivial A := CharP.nontrivial_of_char_ne_one (R := A) (Fact.out : p.Prime).ne_one
  have hN : N ≠ ⊤ := fun he => bot_ne_top (Ideal.radical_eq_top.mp he)
  have hn : N ^ (n + 1) ≤ N := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := N) (Nat.le_add_left 1 n)
  let : Nontrivial (A ⧸ N ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hN hn)
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (Ideal.Quotient.mk (N ^ (n + 1))), CharP.cast_eq_zero A p, map_zero]

private abbrev nilQuotient (n : ℕ) : A →ₐ[k] A ⧸ N ^ (n + 1) :=
  Ideal.Quotient.mkₐ k _

private def nilReduction (n : ℕ) : M →ₗ[W] Full p (A ⧸ N ^ (n + 1)) :=
  (Full.map (nilQuotient k A n)).comp (primitives p k A).subtype

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
private theorem nilReduction_coeff (n : ℕ) (x : M) (i : ℕ) :
    (nilReduction p k A n x).coeff i = nilQuotient k A n (x.val.coeff i) := rfl

/-- Primitive covectors whose entries belong to the \((n+1)\)st
power of the nilradical. -/
abbrev nilFiltration (n : ℕ) : Submodule W M :=
  LinearMap.ker (nilReduction p k A n)

theorem mem_nilFiltration (n : ℕ) (x : M) :
    x ∈ nilFiltration p k A n ↔ x.val.coeff 0 ∈ N ^ (n + 1) := by
  constructor
  · intro hx
    have he := congrArg (fun z : Full p (A ⧸ N ^ (n + 1)) => z.coeff 0) hx
    rw [nilReduction_coeff, Full.coeff_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  · intro hx
    rw [LinearMap.mem_ker]
    apply Full.ext
    intro i
    rw [nilReduction_coeff, Full.coeff_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [verschiebung_coeff_eq_coordinateVerschiebung]
      exact coordinateVerschiebung_mem_nilradical_pow p k A ih

private def layerIdeal (n : ℕ) : Ideal (A ⧸ N ^ (n + 2)) :=
  Ideal.map (nilQuotient k A (n + 1)).toRingHom (N ^ (n + 1))

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
private theorem layerIdeal_square (n : ℕ) : layerIdeal k A n ^ 2 = ⊥ := by
  change (Ideal.map (Ideal.Quotient.mk (N ^ (n + 2))) (N ^ (n + 1))) ^ 2 = ⊥
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← pow_mul]
  exact Ideal.pow_le_pow_right (by omega)

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
private theorem nilReduction_layer (n : ℕ) (x : nilFiltration p k A n) (i : ℕ) :
    (nilReduction p k A (n + 1) x.val).coeff i ∈ layerIdeal k A n := by
  have he := congrArg (fun z : Full p (A ⧸ N ^ (n + 1)) => z.coeff i) x.property
  rw [nilReduction_coeff, Full.coeff_zero] at he
  exact Ideal.mem_map_of_mem (nilQuotient k A (n + 1)).toRingHom
    (Ideal.Quotient.eq_zero_iff_mem.mp he)

attribute [local instance] WittCovector.Full.residueModule

private def layerCoeff (n : ℕ) : nilFiltration p k A n →ₗ[W] A ⧸ N ^ (n + 2) where
  toFun x := (nilReduction p k A (n + 1) x.val).coeff 0
  map_add' x y := by
    change (nilReduction p k A (n + 1) (x.val + y.val)).coeff 0 = _
    rw [map_add, Full.coeff_add_of_square_zero (layerIdeal_square k A n)
      (nilReduction_layer p k A n x) (nilReduction_layer p k A n y)]
  map_smul' a x := by
    change (nilReduction p k A (n + 1) (a • x.val)).coeff 0 = _
    rw [map_smul, Full.coeff_smul_of_square_zero (layerIdeal_square k A n)
      (nilReduction_layer p k A n x)]
    rw [RingHom.id_apply, show inverseFrobeniusIter p k 0 a = a from rfl]
    change _ = (a.coeff 0) • (nilReduction p k A (n + 1) x.val).coeff 0
    rw [Algebra.smul_def]
    exact mul_comm _ _

private local instance finite_nilQuotient (n : ℕ) : Module.Finite k (A ⧸ N ^ (n + 1)) :=
  Module.Finite.of_surjective (nilQuotient k A n).toLinearMap (Ideal.Quotient.mkₐ_surjective k _)

private theorem layerCoeff_kernel (n : ℕ) (x : nilFiltration p k A n)
    (h : layerCoeff p k A n x = 0) : x.val ∈ nilFiltration p k A (n + 1) := by
  apply (mem_nilFiltration p k A (n + 1) x.val).mpr
  change nilQuotient k A (n + 1) (x.val.val.coeff 0) = 0 at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

private theorem finiteLength_nilFiltration_step (n : ℕ)
    (hn : IsFiniteLength W (nilFiltration p k A (n + 1))) :
    IsFiniteLength W (nilFiltration p k A n) :=
  finiteLength_layer (nilFiltration p k A n) (nilFiltration p k A (n + 1))
    (layerCoeff p k A n) (layerCoeff_kernel p k A n) hn
    (finiteLength_residue p k (A ⧸ N ^ (n + 2)))

private theorem finiteLength_nilFiltration_zero : IsFiniteLength W (nilFiltration p k A 0) := by
  let : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have hz : nilFiltration p k A m = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h := (mem_nilFiltration p k A m x).mp hx
    rw [pow_succ, hm, zero_mul] at h
    rw [Submodule.mem_bot]
    apply coeff_zero_injective p k
    exact Ideal.mem_bot.mp h
  have hlen (j : ℕ) : ∀ n : ℕ, n + j = m → IsFiniteLength W (nilFiltration p k A n) := by
    induction j with
    | zero =>
      intro n h
      rw [Nat.add_zero] at h
      rw [h, hz]
      exact IsFiniteLength.of_subsingleton
    | succ j ih =>
      intro n h
      exact finiteLength_nilFiltration_step p k A n (ih (n + 1) (by omega))
  exact hlen m 0 (Nat.zero_add _)

/-- A finite coordinate bialgebra with \(p\)-power torsion primitive covectors
has a primitive Witt module of finite length. -/
theorem finiteLength_of_pow_smul_eq_zero (n : ℕ) (h : ∀ x : M, (p : W) ^ n • x = 0) :
    IsFiniteLength W M := by
  let f := nilReduction p k A 0
  let : IsReduced (A ⧸ N ^ (0 + 1)) := by
    rw [Nat.zero_add, pow_one]
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact finiteLength_of_ker_range f (finiteLength_nilFiltration_zero p k A)
    (finiteLength_of_reduced_full_torsion p k _ (LinearMap.range f) n (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      rw [← map_smul, h, map_zero]))

end Nilradical

section GroupScheme

open _root_.AlgebraicGeometry CategoryTheory
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

attribute [local instance] coordinateCharP

/-- The primitive Witt module of a finite commutative group scheme killed
by a power of \(p\) has finite length. -/
theorem finiteLength_of_finitePTorsion_groupScheme (T : FinitePGroupScheme p k) :
    IsFiniteLength (WittVector p k) (ofGroupScheme p k T.G) := by
  obtain ⟨n, hn⟩ := T.killed
  let : Module.Finite k (hopfAlgebra T.G.toGrp) := hopfAlgebra_finite T.G.toGrp
  let : Coalgebra.IsCocomm k (hopfAlgebra T.G.toGrp) := hopfAlgebra_isCocomm T.G.toGrp
  exact finiteLength_of_pow_smul_eq_zero p k (hopfAlgebra T.G.toGrp) n
    (pow_smul_eq_zero_of_group_nsmul_eq_zero p k T.G n hn)

end GroupScheme

end Langlands.DieudonneCovectors
