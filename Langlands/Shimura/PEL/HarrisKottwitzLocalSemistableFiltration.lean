import Langlands.AbelianScheme.LocalSemistablePoint
import Langlands.AbelianScheme.LocalSemistableResidue
import Langlands.AbelianScheme.Tate.SemistablePointFiltration
import Langlands.Shimura.PEL.HarrisKottwitzLocalGoodReduction

/-! # Local filtration at a Frobenius fixed point -/
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing ValuativeRel
open Langlands.AbelianScheme Langlands.AbelianScheme.Tate
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GaloisRepresentation Langlands.LocalGalois
open NumberField
open scoped Valued

namespace Langlands.Shimura.PEL.HarrisKottwitz
open private localGaloisSpecIso_pow_hom from Langlands.Shimura.PEL.HarrisKottwitzLocalGoodReduction

variable {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "Fv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "O" => v.valuationSubringAtPrime F
local notation "sp[" g "]" => Spec.map (CommRingCat.ofHom (RingEquiv.toRingHom (AlgEquiv.toRingEquiv g)))
local notation "g[" j "]" => geometricFrobeniusLift v ^ j

/-- A prime away from the residue characteristic is a unit for the original completion norm. -/
theorem isUnit_baseIntegers_of_residue {p : ℕ} (hp : (p : ResidueField O) ≠ 0) :
    IsUnit (p : baseIntegers Fv) := by
  have hn : (p : LocalResidueClosure v) ≠ 0 := by
    simpa using (map_ne_zero_iff (localGeometricResidueMap v) (localGeometricResidueMap v).injective).mpr hp
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  intro he
  exact hn (by simpa using congrArg (algebraMap (ResidueField (baseIntegers Fv))
    (LocalResidueClosure v)) he)

variable {S : Scheme.{0}} (s : Spec (.of (AlgebraicClosure (Global.FiniteCompletion F v))) ⟶ S) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
  (B : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- A local inertia element whose inverse loop and inverse Frobenius loop
carry the Tate filtration of the expected parameter. -/
def HasLocalPointFiltration (j : ℕ) (hfix : sp[g[j]] ≫ s = s) : Prop :=
  ∃ τ ∈ localInertia v, ∀ hτ : sp[τ] ≫ s = s,
    HasPointFiltration s fs B p hu (a := localGaloisSpecIso v (g[j]))
      (b := localGaloisSpecIso v τ) hfix hτ (residueCardinality v ^ j)

private theorem lift_fixed_embedding {L : Type} [Field L] [Algebra Fv L]
    (i : L →ₐ[Fv] Ω) (g : LocalGroup v) (hg : g.toAlgHom.comp i = i) :
    letI := i.toAlgebra
    letI : IsScalarTower Fv L Ω := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
    ∃ σ : Gal(Ω/L), σ.restrictScalars Fv = g⁻¹ := by
  let := i.toAlgebra
  let a : Gal(Ω/L) := { g.toRingEquiv with commutes' := fun x => DFunLike.congr_fun hg x }
  exact ⟨a⁻¹, rfl⟩

set_option maxHeartbeats 1500000 in
/-- Potential semistable reduction gives the local point filtration for
any positive geometric Frobenius power fixing the point. -/
theorem hasLocalPointFiltration_of_semistable (hp : (p : ResidueField O) ≠ 0)
    (hB : HasLocalSemistablePoint Fv s B) {j : ℕ} (hj : 0 < j) (hfix : sp[g[j]] ≫ s = s) :
    HasLocalPointFiltration v s fs B p hu j hfix := by
  obtain ⟨L, _, _, hL, _, _, hloc, i, f, N, hs, hf, hN⟩ := hB
  let : Algebra L Ω := i.toAlgebra
  have : IsScalarTower Fv L Ω := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsSepClosure L Ω := ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable Fv L Ω⟩
  have hpL : IsUnit (p : 𝒪[L]) := by
    simpa using (isUnit_baseIntegers_of_residue v hp).map (hs.integerMap Fv L)
  obtain ⟨τ, hτ⟩ := exists_semistablePointFiltration s fs B p hu L f hf N hN hpL
  let k : LocalGroup v := (τ.val.restrictScalars Fv)⁻¹
  have hk : k ∈ localInertia v := (localInertia v).inv_mem (show τ.val.restrictScalars Fv ∈
    localInertia v from hs.restrict_inertia Fv L Ω τ)
  refine ⟨k, hk, fun hfixk => ?_⟩
  obtain ⟨e, he, hc⟩ := hs.residue_card Fv L
  have hcard : Nat.card 𝓀[L] = residueCardinality v ^ e := by
    rw [hc, Global.CompletionResidue.card_residueField]; rfl
  let P := localGoodReductionFrobeniusPowers v i hj he hcard
  let d := P.val.1
  let m := P.val.2
  obtain ⟨σ, hσ⟩ := lift_fixed_embedding v i (g[j] ^ d) P.property.2.2.1
  have hm : Nat.card 𝓀[L] ^ m = residueCardinality v ^ (j * d) := P.property.2.2.2
  have hres : NeronBaseChange.IsArithmeticResiduePower L Ω σ m := by
    apply (hs.residuePower_iff Fv L Ω σ (Nat.card 𝓀[L] ^ m)).mp
    intro x
    rw [hσ, ← pow_mul, hm]
    exact localResidueAction_geometricFrobeniusLift_pow_inv_apply v (j * d) x
  let a := localGaloisSpecIso v (g[j])
  have ha : a.hom ≫ s = s := hfix
  have hd := pointPrecomposition_pow_fixed ha d
  have heq : (Aut.of a ^ d).asIso = localGaloisSpecIso v (g[j] ^ d) :=
    Iso.ext (localGaloisSpecIso_pow_hom v (g[j]) d)
  have hσa : sp[σ] = (Aut.of a ^ d).asIso.inv := by
    rw [heq]
    change sp[σ.restrictScalars Fv] = _
    rw [hσ]
    rfl
  have hτk : sp[τ.val] = (localGaloisSpecIso v k).inv := by
    change sp[τ.val.restrictScalars Fv] = sp[k⁻¹]
    rfl
  have ht := hτ σ m P.property.2.1 hres _ (localGaloisSpecIso v k) hd hfixk hσa hτk
  rw [hm, pow_mul] at ht
  exact HasPointFiltration.of_pow s fs B p hu ha hd (b := localGaloisSpecIso v k) hfixk
    P.property.1 (pointPrecompositionAut_pow ha d hd) ht

end Langlands.Shimura.PEL.HarrisKottwitz
