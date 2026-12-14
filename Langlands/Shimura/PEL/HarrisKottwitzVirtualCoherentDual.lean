import Langlands.Geometry.FormalGroup.DieudonneCoherentDual
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod

/-! # Integral duality from a coherent finite comparison -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme.Cartier

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne.FiniteSource
open FiniteDieudonneRealization
open GroupScheme.Cartier.FiniteDual

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "h" => finiteCartierDualExactness.{0}
variable (d : FiniteSource p k) (c : d.D.CoherentDual)
local notation "A" G:max => d.D.system G
local notation "B" G:max => d.D.system (PDivisibleGroup.dual G h)

/-- Use the chosen finite pairings at every level of the actual dual tower. -/
def towerPairing (G : Tower) : (B G).sections ≃ₗ[W] Module.Dual W (A G).sections :=
  pairedEquiv (A G) (B G) (fun n => c.e (level G n))
    (fun {m n} i y => c.natural (level G n) (level G m) (G.transfer (homOfLE i)) y)

theorem towerPairing_ev (G : Tower) (y : (B G).sections) (n : ℕ) (x : (A G).sections) :
    c.e (level G n) ((B G).ev n y) ((A G).ev n x) = residue n (d.towerPairing c G y x) :=
  pairedEquiv_ev (A G) (B G) (fun n => c.e (level G n))
    (fun {i j} hij z => c.natural (level G j) (level G i) (G.transfer (homOfLE hij)) z) y n x

/-- The finite source with the specified coherent duality on its integral modules. -/
def withDual : VirtualDieudonne p k := by
  let u := d.towerPairing c
  have hu := d.towerPairing_ev c
  refine { charP := inferInstance, perfect := inferInstance, exactness := h,
           realization := d.D.integral, cotangent := d.D.integral_cotangent d.cotangent d.affine,
           dual := u, intertwines := ?_, natural := ?_ }
  · intro G
    constructor
    · intro y
      apply LinearMap.ext
      intro x
      change d.towerPairing c G ((B G).limit.F y) x = σ (d.towerPairing c G y ((A G).limit.V x))
      apply residue_ext
      intro n
      rw [← hu, residue_apply, ← frac_frob]
      apply (c.adjoint (level G n) ((B G).ev n y) ((A G).ev n x) _).1
      exact (hu G y n ((A G).limit.V x)).trans (residue_apply n _)
    · intro y
      apply LinearMap.ext
      intro x
      change d.towerPairing c G ((B G).limit.V y) x = (σ).symm (d.towerPairing c G y ((A G).limit.F x))
      apply residue_ext
      intro n
      rw [← hu, residue_apply, ← frac_frob_inv]
      apply (c.adjoint (level G n) ((B G).ev n y) ((A G).ev n x) _).2
      exact (hu G y n ((A G).limit.F x)).trans (residue_apply n _)
  · intro G H f y
    apply LinearMap.ext
    intro x
    change d.towerPairing c H ((d.D.pull (PDivisibleGroup.Hom.dual f h)).val y) x =
      d.towerPairing c G y ((d.D.pull f).val x)
    apply residue_ext
    intro n
    rw [← hu, ← hu]
    exact DFunLike.congr_fun (c.natural (level G n) (level H n) (f.app n) ((B G).ev n y))
      ((A H).ev n x)

/-- The transpose along any Cartier evaluation map is the negative. -/
def Skew (T : FinitePGroupScheme p k) (a : T.G ⟶ T.dual.G) : Prop :=
  ∀ (b : T.G ⟶ T.dual.dual.G),
    (∀ (S : Over (Spec (CommRingCat.of k))) (x : S ⟶ T.G.X) (y : S ⟶ T.dual.G.X),
      finiteSchemePairing T.dual.G S (x ≫ b.toMul.hom.hom) y =
        finiteSchemePairing T.G S y x) → b ≫ schemeDualMap a = -a

/-- Skewness on all finite levels implies alternation over the Witt ring. -/
theorem towerPairing_alternating (G : Tower) (a : G ⟶ G.dual h)
    (ha : ∀ n : ℕ, Skew (level G n) (a.app n))
    (y : (B G).sections) : d.towerPairing c G y ((d.D.pull a).val y) = 0 := by
  have he : d.towerPairing c G y ((d.D.pull a).val y) =
      -d.towerPairing c G y ((d.D.pull a).val y) := by
    apply residue_ext
    intro n
    rw [map_neg, ← d.towerPairing_ev]
    exact c.skew (level G n) (a.app n) (ha n) ((B G).ev n y) ((B G).ev n y)
  apply (mul_eq_zero.mp (show (2 : W) * _ = 0 from (two_mul _).trans (eq_neg_iff_add_eq_zero.mp he))).resolve_left
  let : CharZero (FractionRing W) := charZero_of_injective_ringHom
    (DieudonneModule.padicToWittFraction p k).injective
  intro hz
  apply (two_ne_zero : (2 : FractionRing W) ≠ 0)
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap W (FractionRing W)) hz

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne.FiniteSource
