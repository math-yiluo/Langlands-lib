import Langlands.Endoscopy.GeometricTransfer.KArrowSquare
import Langlands.Endoscopy.GeometricTransfer.KHalfComparison

/-! # Comparison with the pairing of a character presentation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup M]
  {D : Coordinates conjugation A B} (P : Presentation D M)

/-- The arrow of tori associated with the inclusion of the relations. -/
def arrow : Arrow M P.r.ker := ⟨P.source, P.relations, P.r.ker.subtype, P.relation_eq⟩

/-- View a locally constant dual cochain as a continuous one in integral coordinates. -/
def continuousMap : P.weilDual.Map P.arrow.dual where
  f₀ := MonoidHom.id _
  f₁ := MonoidHom.id _
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h q := (IsLocallyConstant.comp h (fun a => a q)).continuous

variable {P} {x : P.CocyclesInput} {y : P.WeilInput}

theorem restrict_one (hy : P.weilDual.IsCycle y) :
    Arrow.restrict (P.continuousMap.cycle hy) = 1 := by
  apply MonoidHom.ext
  intro z
  have hc : IsLocallyConstant y.1 := hy.1
  have he := (hc.comp_continuous RealWeil.ofComplex.continuous).apply_eq_of_preconnectedSpace z 1
  change y.1 (RealWeil.ofComplex z) = y.1 (RealWeil.ofComplex 1) at he
  rw [map_one] at he
  have h := hy.2.1 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact he.trans (mul_left_cancel (h.symm.trans (mul_one (y.1 1)).symm))

variable (P) [Module.Free ℤ (Additive M)] [Module.Free ℤ (Additive P.r.ker)]
  [Module.Finite ℤ (Additive M)] [Module.Finite ℤ (Additive P.r.ker)]

theorem pair_continuous (hx : P.geometric.IsCycle x) (hy : P.weilDual.IsCycle y) :
    P.arrow.pairing.pair x (P.continuousMap.push y) = P.logPairing.pair x y := by
  obtain ⟨s⟩ := logs_nonempty hx
  let r : P.arrow.Logs x := ⟨s.f, s.g, s.l, s.t, s.hf, s.hg, s.hl, s.ht⟩
  change P.arrow.value _ _ = P.logValue _ _
  rw [P.arrow.value_eq r hx (P.continuousMap.cycle hy), P.logValue_eq s hx hy,
    Arrow.Logs.eval, restrict_one hy, contract_one, mul_one]
  rfl

variable {M' N' : Type} [CommGroup M'] [CommGroup N'] {Q : Arrow M' N'}
  (S : Q.Square P.arrow)

/-- Pull a locally constant Weil cycle of the presentation to the given complex. -/
def pull : P.weilDual.Map Q.dual where
  f₀ := S.dual.f₀
  f₁ := S.dual.f₁
  eq₀ := S.dual.eq₀
  eq₁ := S.dual.eq₁
  comm := S.dual.comm
  regular c h := S.dual.regular c (P.continuousMap.regular c h)

variable [Module.Free ℤ (Additive M')] [Module.Free ℤ (Additive N')]
  [Module.Finite ℤ (Additive M')] [Module.Finite ℤ (Additive N')]

theorem natural : TorusComplex.Natural S.geometric (P.pull S) Q.pairing P.logPairing := by
  intro a b ha hb
  exact (S.natural _ _ ha (P.continuousMap.cycle hb)).trans
    (P.pair_continuous (S.geometric.cycle ha) hb)

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
