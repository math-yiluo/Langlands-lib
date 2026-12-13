import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportAction
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AbelianScheme.Tate.WeilAlongHom0
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof

/-! # The adelic action on the rational Tate module and adjunction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped TensorProduct NumberField

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

universe u
variable {Y : Scheme.{u}} {X : AbelianScheme Y} (T : Over Y)
  {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "Af" => PrimeToFiniteAdeles p
local notation "M" => Tate.RationalAway X T p
local notation "P₀" => (fun m : ℕ => m.Coprime p)
local notation "modAway" => GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
local notation "towerAway" => GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower X.toGrp T hAway

/-- The rational endomorphism algebra acting by linear maps over the away adeles. -/
def endAction (X : AbelianScheme Y) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower X.toGrp T hAway
    End0 X →ₐ[ℚ] Module.End Af (Tate.RationalAway X T p) := by
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower X.toGrp T hAway
  let r := Tate.rationalEndAction X T P₀
  exact RingHom.toRatAlgHom
    { toFun := fun f : End0 X => Tate.primeToFiniteAdeleHomMap T hAway f.asHom
      map_zero' := LinearMap.ext (fun x => LinearMap.congr_fun (map_zero r) x)
      map_one' := LinearMap.ext (fun x => LinearMap.congr_fun (map_one r) x)
      map_add' := fun a b => LinearMap.ext (fun x => LinearMap.congr_fun (map_add r a b) x)
      map_mul' := fun a b => LinearMap.ext (fun x => LinearMap.congr_fun (map_mul r a b) x) }

theorem endAction_commute (a b : End0 X)
    (hab : comp0 X X X a.asHom b.asHom = comp0 X X X b.asHom a.asHom) (x : M) :
    endAction T hAway X a (endAction T hAway X b x) =
      endAction T hAway X b (endAction T hAway X a x) := by
  have he := congrArg (fun f : Hom0 X X => Tate.rationalHomMap T P₀ f x) hab.symm
  exact (LinearMap.congr_fun (Tate.rationalHomMap_comp T P₀ b.asHom a.asHom) x).symm.trans
    (he.trans (LinearMap.congr_fun (Tate.rationalHomMap_comp T P₀ a.asHom b.asHom) x))

variable [QuasiSeparatedSpace Y] (P : Prerequisites.{u}) (W : DualWitness X)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})

local notation "DX" => W.dual P
local notation "form" => awayAdelicWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T
local notation "pair" => rationalWeilBilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.inverseBundle W.evaluation compatibility T P₀

theorem change_form (lam : Hom0 X DX) (a : End0 X) (x y : M) :
    form (comp0 X X DX a.asHom lam) hAway x y =
      form lam hAway x (endAction T hAway X a y) :=
  congrArg (pair x) (LinearMap.congr_fun (Tate.rationalHomMap_comp T P₀ a.asHom lam) y)

theorem adjoint_form (lam : Hom0 X DX) (a b : End0 X)
    (hab : comp0 X X DX b.asHom lam = comp0 X DX DX lam (W.rationalMap P W a.asHom))
    (x y : M) : form lam hAway (endAction T hAway X a x) y =
      form lam hAway x (endAction T hAway X b y) := by
  have he := congrArg (fun f : Hom0 X DX => Tate.rationalHomMap T P₀ f y) hab.symm
  have hmap := (LinearMap.congr_fun (Tate.rationalHomMap_comp T P₀ lam
    (W.rationalMap P W a.asHom)) y).symm.trans
      (he.trans (LinearMap.congr_fun (Tate.rationalHomMap_comp T P₀ b.asHom lam) y))
  exact (rationalWeilBilinearMap_rationalHomMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.hasDual
    W.inverseBundle W.evaluation W.inverseBundle W.evaluation compatibility T
    P₀ W.geometry W.geometry (W.additivity P W) a.asHom x (Tate.rationalHomMap T P₀ lam y)).trans
      (congrArg (pair x) hmap)

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local notation "Tw" => TateTwist.Divisibility.RationalAway Γ(T.left, ⊤) p
local notation "twMod" => TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway

/-- The factor on the Tate twist absorbs both the adelic multiplier and a rational rescaling. -/
theorem transport_form {S : Type} [CommRing S] [Algebra ℚ S]
    (lam : Hom0 X DX) (i : S →ₐ[ℚ] End0 X) (σ : S →ₐ[ℚ] S)
    (hadj : ∀ t, comp0 X X DX (i (σ t)).asHom lam =
      comp0 X DX DX lam (W.rationalMap P W (i t).asHom))
    (a : S) (b : PrimeToFinitePlace p → S) (s : Afˣ) (z : (Af ⊗[ℚ] S)ˣ)
    (hz : ∀ w : PrimeToFinitePlace p, (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b w = eval p w s.val •
      component w ((1 : Af) ⊗ₜ[ℚ] a * Algebra.TensorProduct.map (AlgHom.id Af Af) σ z.val * z.val))
    (q : ℚˣ) :
    letI := modAway
    letI := towerAway
    letI := twMod
    let e := reframe ((endAction T hAway X).comp i) z
    ∀ l : Tw ≃ₗ[Af] Af, ∃ l' : Tw ≃ₗ[Af] Af, ∀ w x y,
      eval p w (l' (form (comp0 X X DX (q.val • i a).asHom lam) hAway (e x) (e y))) =
        eval p w (l (form (comp0 X X DX (i (b w)).asHom lam) hAway x y)) := by
  let := modAway
  let := towerAway
  let := twMod
  let rho := (endAction T hAway X).comp i
  intro e l
  let B : M →ₗ[Af] M →ₗ[Af] Af := (form lam hAway).compr₂ l.toLinearMap
  have hB (t : S) (x y : M) : B (rho t x) y = B x (rho (σ t) y) :=
    congrArg l (adjoint_form T hAway P W compatibility lam _ _ (hadj t) x y)
  let u := Units.map (algebraMap ℚ Af).toMonoidHom q
  refine ⟨l.trans (LinearEquiv.smulOfUnit (s * u⁻¹)), fun w x y => ?_⟩
  rw [change_form, change_form]
  change eval p w ((s * u⁻¹).val * B (e x) (endAction T hAway X (q.val • i a) (e y))) =
    eval p w (B x (rho (b w) y))
  rw [reframe_pairing rho B σ hB w a (b w) s.val z (hz w) x y, map_smul,
    LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul Af q.val, map_smul, smul_eq_mul]
  change eval p w ((s * u⁻¹).val * (u.val * B (e x) (rho a (e y)))) = _
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right, map_mul]


end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
