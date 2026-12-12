import Langlands.Shimura.PEL.HarrisKottwitzClosedPointLift
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientReductionWitness

/-! # Local Frobenius powers for a good abelian model -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Langlands.AbelianScheme Langlands.AbelianScheme.Tate
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open NumberField
open scoped Padic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "Fv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "OΩ" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "κ" => LocalResidueClosure v
local notation "O" => v.valuationSubringAtPrime F
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "g[" j "]" => geometricFrobeniusLift v ^ j

private theorem specMap_comp {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
    (f : R →+* T) (g : T →+* U) : sp[g.comp f] = sp[g] ≫ sp[f] := by
  rw [← Spec.map_comp]
  rfl

/-- The isomorphism of the spectrum induced by a local field automorphism. -/
def localGaloisSpecIso (g : LocalGroup v) : Spec (.of Ω) ≅ Spec (.of Ω) :=
  Scheme.Spec.mapIso g.toRingEquiv.toCommRingCatIso.op

private theorem localGaloisSpecIso_pow_hom (g : LocalGroup v) (d : ℕ) :
    (Aut.of (localGaloisSpecIso v g) ^ d).asIso.hom = sp[(g ^ d).toRingHom] := by
  induction d with
  | zero => exact (Spec.map_id _).symm
  | succ d ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, ih]
    change sp[g.toRingHom] ≫ sp[(g ^ d).toRingHom] = _
    rw [← specMap_comp, pow_succ' g d]
    rfl

private def galoisPostcomposition (L : Type) [Field L] [Algebra Fv L] :
    LocalGroup v →* Equiv.Perm (L →ₐ[Fv] Ω) where
  toFun g :=
    { toFun := fun i => g.toAlgHom.comp i
      invFun := fun i => g.symm.toAlgHom.comp i
      left_inv := fun i => AlgHom.ext (fun x => g.symm_apply_apply (i x))
      right_inv := fun i => AlgHom.ext (fun x => g.apply_symm_apply (i x)) }
  map_one' := Equiv.ext (fun _ => AlgHom.ext (fun _ => rfl))
  map_mul' _ _ := Equiv.ext (fun _ => AlgHom.ext (fun _ => rfl))

/-- A positive power of local geometric Frobenius fixes an embedding of a
finite extension. The exponent can be chosen to match a power of the residue
cardinality of that extension. -/
def localGoodReductionFrobeniusPowers {L : Type} [Field L] [Algebra Fv L]
    [FiniteDimensional Fv L] (i : L →ₐ[Fv] Ω)
    {j e kCard : ℕ} (hj : 0 < j) (he : 0 < e) (hcard : kCard = residueCardinality v ^ e) :
    {dm : ℕ × ℕ // 0 < dm.1 ∧ 0 < dm.2 ∧
      (g[j] ^ dm.1).toAlgHom.comp i = i ∧ kCard ^ dm.2 = residueCardinality v ^ (j * dm.1)} := by
  let τ := galoisPostcomposition v L (g[j])
  let d₀ := orderOf τ
  let d := d₀ * e
  let m := j * d₀
  have hd₀ : 0 < d₀ := orderOf_pos τ
  refine ⟨(d, m), Nat.mul_pos hd₀ he, Nat.mul_pos hj hd₀, ?_, ?_⟩
  · have hd : τ ^ d = 1 := by rw [pow_mul, pow_orderOf_eq_one, one_pow]
    change galoisPostcomposition v L (g[j]) ^ d = 1 at hd
    rw [← map_pow] at hd
    exact congrArg (fun σ : Equiv.Perm (L →ₐ[Fv] Ω) => σ i) hd
  · rw [hcard, ← pow_mul]
    congr 1
    dsimp only [m, d]
    ac_rfl

private theorem residueAction_comp_geometricFrobenius
    {k : Type} [Field k] [Fintype k] (i : κ →+* AlgebraicClosure k)
    (n m : ℕ) (hcard : Nat.card k ^ m = residueCardinality v ^ n) :
    i.comp (localResidueAction v (g[n])).toRingHom =
      ((FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) ^ m).toRingHom.comp i := by
  let α := localResidueAction v (g[n])
  let β := FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ^ m
  have hβ (x : AlgebraicClosure k) : β⁻¹ x = x ^ (Nat.card k ^ m) := by
    dsimp only [β]
    rw [← inv_pow, FiniteField.geometricFrobeniusAlgEquivOfAlgebraic_eq_inv, inv_inv,
      AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]
  have hinv (x : κ) : i (α⁻¹ x) = β⁻¹ (i x) := by
    dsimp only [α]
    rw [← map_inv, localResidueAction_geometricFrobeniusLift_pow_inv_apply, hβ, map_pow, hcard]
  ext x
  change i (α x) = β (i x)
  have h := congrArg β (hinv (α x))
  simpa only [← AlgEquiv.mul_apply, mul_inv_cancel, inv_mul_cancel, AlgEquiv.one_apply] using h.symm

set_option maxHeartbeats 3000000 in
/-- A compatible integral model over a finite extension of the completion
supplies the Frobenius power comparison at the geometric generic point. -/
theorem tateFrobeniusPowerComparison_of_localGoodReduction
    {S : Scheme.{0}} {s : Spec (.of Ω) ⟶ S} (B : AbelianScheme S)
    {L : Type} [Field L] [Algebra Fv L] [FiniteDimensional Fv L] (i : L →ₐ[Fv] Ω)
    (f : Spec (.of L) ⟶ S) (hf : sp[i.toRingHom] ≫ f = s)
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra R L] [Algebra O R]
    [IsLocalHom (algebraMap O R)]
    (q : R →+* OΩ) [IsLocalHom q] (hq : (OΩ).subtype.comp q = i.toRingHom.comp (algebraMap R L))
    (hqO : q.comp (algebraMap O R) = valuationSubringToLocalClosureIntegers v)
    (G : AbelianScheme (Spec (.of R)))
    (iso : (AbelianScheme.baseChange f).obj B ≅ (AbelianScheme.baseChange (Spec.algebraMap R L)).obj G)
    [Fintype (ResidueField R)]
    {p : ℕ} [Fact p.Prime] (hp : (p : ResidueField R) ≠ 0)
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    {j : ℕ} (hj : 0 < j) (hfix : sp[(g[j]).toRingHom] ≫ s = s) :
    TateFrobeniusPowerComparison (ℓ := p)
      (PrimeAdic.rationalMonodromy s (geometricFiberFinite s) torsionFiniteEtale B p hu
        (pointPrecompositionAut (hs := geometricFiberFinite s) (g := localGaloisSpecIso v (g[j]))
          hfix)⁻¹).toLinearMap (residueCardinality v ^ j) := by
  let k := ResidueField R
  let k₀ := ResidueField O
  let : Fintype k₀ := Fintype.ofFinite k₀
  let : Algebra k₀ k := (ResidueField.map (algebraMap O R)).toAlgebra
  let e := Module.finrank k₀ k
  have he : 0 < e := Module.finrank_pos
  have hcard : Nat.card k = residueCardinality v ^ e := by
    rw [← placeResidueField_card v, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := k₀) (V := k)]
  let a := localGaloisSpecIso v (g[j])
  let powers := localGoodReductionFrobeniusPowers v i hj he hcard
  let d := powers.val.1
  let m := powers.val.2
  let τ := g[j * d]
  have hτ : g[j] ^ d = τ := (pow_mul _ _ _).symm
  have ha : (Aut.of a ^ d).asIso.hom = sp[τ.toRingHom] := by
    rw [localGaloisSpecIso_pow_hom, hτ]
  have hi : τ.toRingHom.comp i.toRingHom = i.toRingHom := by
    rw [← hτ]
    exact congrArg AlgHom.toRingHom powers.property.2.2.1
  have hqfix : (localClosureIntegerAut v τ).toRingHom.comp q = q := by
    apply RingHom.ext
    intro x
    apply (OΩ).subtype_injective
    have H : (OΩ).subtype (q x) = i (algebraMap R L x) := RingHom.congr_fun hq x
    exact (congrArg (fun y : Ω => τ.toRingHom y) H).trans
      ((RingHom.congr_fun hi (algebraMap R L x)).trans H.symm)
  have hgen : sp[i.toRingHom] ≫ Spec.algebraMap R L = sp[(OΩ).subtype] ≫ sp[q] :=
    (specMap_comp _ _).symm.trans ((congrArg (fun t => sp[t]) hq.symm).trans (specMap_comp _ _))
  have ht : (Aut.of a ^ d).asIso.hom ≫ sp[i.toRingHom] = sp[i.toRingHom] := by
    rw [ha, ← specMap_comp, hi]
  have hδ : localIntegerSpectrumMap v τ ≫ sp[q] = sp[q] := by
    change sp[(localClosureIntegerAut v τ).toRingHom] ≫ sp[q] = _
    rw [← specMap_comp, hqfix]
  have hδr : (Aut.of a ^ d).asIso.hom ≫ sp[(OΩ).subtype] =
      sp[(OΩ).subtype] ≫ localIntegerSpectrumMap v τ := by
    rw [ha, localIntegerSpectrumMap_genericPoint]
  let : Algebra k κ := (ResidueField.map q).toAlgebra
  let : Algebra k₀ κ := placeClosedResidueAlgebra v
  let : IsScalarTower k₀ k κ := IsScalarTower.of_algebraMap_eq' (by
    change localGeometricResidueMap v = (ResidueField.map q).comp (ResidueField.map (algebraMap O R))
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := residue_surjective (R := O) x
    change ResidueField.map (valuationSubringToLocalClosureIntegers v) (residue O y) =
      ResidueField.map q (ResidueField.map (algebraMap O R) (residue O y))
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
    exact congrArg (residue OΩ) (RingHom.congr_fun hqO y).symm)
  let : IsStrictlyHenselianLocalRing OΩ := localClosureIntegers_isStrictlyHenselian v
  let : IsAlgClosure k₀ κ := placeClosedResidue_isAlgClosure v
  let : Algebra.IsAlgebraic k κ := Algebra.IsAlgebraic.tower_top (K := k₀) k
  let u : κ →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let z := sp[u.toRingHom] ≫ Scheme.closedGeometricPoint OΩ
  have hz : z ≫ sp[q] = Spec.algebraMap k (AlgebraicClosure k) ≫ sp[residue R] := by
    change (sp[u.toRingHom] ≫ sp[residue OΩ]) ≫ sp[q] = _
    rw [Category.assoc, ← specMap_comp, ← specMap_comp, ← specMap_comp]
    apply congrArg (fun t => sp[t])
    ext x
    change u ((residue OΩ) (q x)) = algebraMap k (AlgebraicClosure k) (residue R x)
    rw [← ResidueField.map_residue q]
    exact u.commutes _
  have hδz : (specGeometricFrobenius k ^ m).asIso.hom ≫ z = z ≫ localIntegerSpectrumMap v τ := by
    dsimp only [z]
    rw [Category.assoc (sp[u.toRingHom]) (Scheme.closedGeometricPoint OΩ)
      (localIntegerSpectrumMap v τ), localIntegerSpectrumMap_closedGeometricPoint]
    simp only [← Category.assoc]
    rw [specGeometricFrobenius_pow_hom k m]
    change (sp[_] ≫ sp[u.toRingHom]) ≫ _ =
      (sp[u.toRingHom] ≫ sp[(localResidueAction v τ).toRingHom]) ≫ _
    rw [← specMap_comp u.toRingHom _,
      ← specMap_comp (localResidueAction v τ).toRingHom u.toRingHom,
      residueAction_comp_geometricFrobenius v u.toRingHom (j * d) m powers.property.2.2.2]
  have huR (n : ℕ) : IsUnit ((p ^ n : ℕ) : Γ(Spec (.of R), ⊤)) := by
    have hu' : IsUnit (p : R) := isUnit_of_map_unit (residue R) _ (by simpa using hp.isUnit)
    exact (by simpa using (hu'.pow n).map (Scheme.ΓSpecIso (.of R)).inv.hom)
  exact PrimeAdic.tateFrobeniusPowerComparison_of_goodReduction f (Spec.algebraMap R L)
    sp[i.toRingHom] hf B G iso hu huR hfix d powers.property.1 ht
    OΩ sp[q] sp[(OΩ).subtype] hgen (localIntegerSpectrumMap v τ) hδ hδr hp
    z sp[residue R] hz m powers.property.2.1 hδz _
    (powers.property.2.2.2.trans (pow_mul _ _ _))

end Langlands.Shimura.PEL.HarrisKottwitz
