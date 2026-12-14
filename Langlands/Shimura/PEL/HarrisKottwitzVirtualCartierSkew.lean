import Langlands.Shimura.PEL.HarrisKottwitzVirtualCoherentDual
import Langlands.GroupScheme.Cartier.FiniteDualPairingExt
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWeilTower
import Langlands.AlgebraicGeometry.Picard.FiniteWeilAlternationProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization

/-! # The Cartier transpose of an alternating morphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne.FiniteSource
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (T : FinitePGroupScheme p k) (a : T.G ⟶ T.dual.G)
local notation "R" => CommRingCat.of k

/-- The diagonal of the Cartier pairing is trivial on all test schemes. -/
def Alternating : Prop := ∀ (S : Over (Spec R)) (x : S ⟶ T.G.X),
  finiteSchemePairing T.G S (x ≫ a.toMul.hom.hom) x = 1

omit [Fact p.Prime] in
theorem Alternating.flip (ha : Alternating T a) (S : Over (Spec R)) (x y : S ⟶ T.G.X) :
    finiteSchemePairing T.G S (y ≫ a.toMul.hom.hom) x =
      (finiteSchemePairing T.G S (x ≫ a.toMul.hom.hom) y)⁻¹ := by
  have h := ha S (x * y)
  rw [MonObj.mul_comp, finiteSchemePairing_mul, map_mul, map_mul,
    ha S x, ha S y, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

omit [Fact p.Prime] in
theorem Alternating.skew (ha : Alternating T a) : Skew T a := by
  intro b hb
  change Additive.ofMul (b ≫ schemeDualMap a).toMul = Additive.ofMul (-a).toMul
  apply congrArg Additive.ofMul
  apply Grp.hom_ext
  apply schemeDualPoint_ext_of_pairing T.G
  intro S x y
  change finiteSchemePairing T.G S (x ≫ b.toMul.hom.hom ≫ (schemeDualMap a).toMul.hom.hom) y =
    finiteSchemePairing T.G S (x ≫ (a.toMul.hom.hom)⁻¹) y
  rw [← Category.assoc, ← finiteSchemePairing_dualMap, hb, ha.flip, GrpObj.comp_inv]
  let z := x ≫ a.toMul.hom.hom
  have ho : finiteSchemePairing T.G S 1 y = 1 := by
    have he := finiteSchemePairing_mul T.G S 1 1 y
    rw [one_mul] at he
    exact (mul_left_cancel ((mul_one (finiteSchemePairing T.G S 1 y)).trans he)).symm
  exact (eq_inv_of_mul_eq_one_right ((finiteSchemePairing_mul T.G S z z⁻¹ y).symm.trans
    (by rw [mul_inv_cancel, ho]))).symm

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne.FiniteSource

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open CategoryTheory.Limits Opposite
namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
open FiniteDieudonneRealization VirtualDieudonne.FiniteSource

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (P : Prerequisites.{0}) {B : AbelianScheme (Spec (CommRingCat.of k))}
    (Y : DualWitness B)

local notation "R" => CommRingCat.of k
local notation "G" => B.pDivisibleGroup p

private local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    IsFinite (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).1
private local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    Flat (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.1
private local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    LocallyOfFinitePresentation (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.2

variable (lam : B ⟶ Y.dual P)

/-- The morphism on finite levels obtained by restricting a polarization
and identifying the target by the Weil character. -/
def weilCartierMap (n : ℕ) : (level (G) n).G ⟶ (level (G) n).dual.G :=
  ((pDivisibleGroupFunctor R p).map lam).app n ≫ (weilLevelIso (p := p) P Y n).hom

theorem weilCartierMap_alternating (hlam : Y.IsPolarization P lam) (n : ℕ) :
    Alternating (level (G) n) (weilCartierMap (p := p) P Y lam n) := by
  intro T x
  let y := x ≫ (((pDivisibleGroupFunctor R p).map lam).app n).toMul.hom.hom
  change finiteSchemePairing ((G).inclusions.obj n) T
    (x ≫ (((pDivisibleGroupFunctor R p).map lam).app n).toMul.hom.hom ≫
      (weilLevelIso (p := p) P Y n).hom.toMul.hom.hom) x = 1
  rw [← Category.assoc, ← schemeDualCharacters_evaluation, weilLevelIso_character]
  have he := relativeFiniteWeilAlternation P.preservation P.square P.universality
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    _ B Y.hasDual Y.geometry Y.inverseBundle Y.evaluation lam hlam (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n)
  change T ⟶ (kernelCommGroupScheme (B.multiplication ((p ^ n : ℕ) : ℤ))).X at x
  have hv := congrArg (fun z => x ≫ z) he
  dsimp only at hv
  erw [← Category.assoc, prod.comp_lift, Category.comp_id, finiteWeilAlongHomPairing_points,
    MonObj.comp_one] at hv
  unfold finiteWeilAlongHomValue at hv
  have hw := finiteWeilValue_incl P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle Y.evaluation (p ^ n) x y
  have hy : y = x ≫ finiteWeilAlongHomTorsionMap P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability Y.hasDual Y.geometry Y.inverseBundle
      Y.evaluation lam (p ^ n) := by
    apply congrArg (fun z => x ≫ z)
    apply (cancel_mono (torsionι (Y.dual P).toGrp ((p ^ n : ℕ) : ℤ)).hom.hom).mp
    exact (congrArg (fun u => u.hom.hom) (torsionMap_ι (groupHom lam) ((p ^ n : ℕ) : ℤ))).trans
      (Langlands.GroupScheme.Tate.kernelLevelMap_ι (groupHom lam) (p ^ n)).symm
  apply hw.symm.trans
  rw [hy]
  exact (congrArg (fun z => z ≫ (mu.incl (Spec R) (p ^ n)).toMul.hom.hom) hv).trans
    (MonObj.one_comp _)

variable [CharP k p] [PerfectRing k p] (d : VirtualDieudonne.FiniteSource p k) (c : d.D.CoherentDual)
local notation "Dcoh" => d.withDual c
local notation "ιW" => weilTowerIso P Y (Dcoh)
local notation "W" => WittVector p k
local notation "M" => (Dcoh).realization.obj (G)

/-- The diagonal of the integral pairing vanishes even at the prime two. -/
theorem integral_alternation (hlam : Y.IsPolarization P lam) (l : Module.Dual W (M).X) :
    l (((Dcoh).realization.mapHom _ _ ((pDivisibleGroupFunctor R p).map lam)).val
      (weilDualLift (P := P) (B := B) (Y := Y) (Δ := Dcoh) (ιW) l)) = 0 := by
  let a := (pDivisibleGroupFunctor R p).map lam ≫ (ιW).hom
  have ha (n : ℕ) : Skew (level (G) n) (a.app n) :=
    Alternating.skew _ _ (weilCartierMap_alternating (p := p) P Y lam hlam n)
  obtain ⟨y, rfl⟩ := ((Dcoh).dual (G)).surjective l
  have he : weilDualLift (P := P) (B := B) (Y := Y) (Δ := Dcoh) (ιW) ((Dcoh).dual (G) y) =
      ((Dcoh).realization.mapHom _ _ (ιW).hom).val y := by
    change ((Dcoh).realization.mapHom _ _ (ιW).hom).val
      (((Dcoh).dual (G)).symm ((Dcoh).dual (G) y)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  have hh := (Dcoh).realization.map_comp _ _ _ ((pDivisibleGroupFunctor R p).map lam) (ιW).hom
  have hy := DFunLike.congr_fun hh y
  have hy2 := congrArg (fun z => d.towerPairing c (G) y z) hy.symm
  exact hy2.trans (d.towerPairing_alternating c (G) a ha y)

/-- A rational polarization gives an alternating rational frame with the coherent realization. -/
theorem alternatingFrame_of_coherent (f : Hom0 B (Y.dual P))
    (hf : ∃ (m : ℕ) (g : B ⟶ Y.dual P),
      0 < m ∧ Y.IsPolarization P g ∧ homToHom0 g = (m : ℚ) • f) :
    AlternatingFrame (P := P) (B := B) (Y := Y) (Δ := Dcoh) (ιW) f := by
  obtain ⟨m, g, hm, hg, he⟩ := hf
  apply alternatingFrame_of_integral (P := P) (B := B) (Y := Y) (Δ := Dcoh) (ιW) f m g hm he
  exact integral_alternation P Y g d c hg

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
