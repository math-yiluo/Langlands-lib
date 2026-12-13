import Langlands.Geometry.FormalGroup.DieudonneResidues

/-! # Serre duality on Dieudonné towers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ι" => algebraMap W L
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "PG" => FinitePGroupScheme p k

open GroupScheme.Cartier GroupScheme.Cartier.FiniteDual

local instance levelFinite (G : Tower) (n : ℕ) : IsFinite (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).1
local instance levelFlat (G : Tower) (n : ℕ) : Flat (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).2.1
local instance levelFP (G : Tower) (n : ℕ) : LocallyOfFinitePresentation (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).2.2

/-- The dual tower only needs Cartier exactness on finite p-groups over this field. -/
def dualTower (hExact : ∀ (T U Z : PG) (i : T.G ⟶ U.G) (q : U.G ⟶ Z.G),
    CommGroupScheme.AffineFppfShortExact i q →
      CommGroupScheme.AffineFppfShortExact (schemeDualMap q) (schemeDualMap i))
    (G : Tower) : Tower where
  inclusions := G.dualInclusions
  transfer i := schemeDualMap (G.inclusions.map i)
  transfer_id n := by
    change schemeDualMap (G.inclusions.map (𝟙 n)) = 𝟙 _
    rw [G.inclusions.map_id, schemeDualMap_id]
  transfer_comp i j := by
    change schemeDualMap (G.inclusions.map (i ≫ j)) =
      schemeDualMap (G.inclusions.map j) ≫ schemeDualMap (G.inclusions.map i)
    rw [Functor.map_comp, schemeDualMap_comp]
  finiteLocallyFree n := schemeDual_finiteLocallyFree (G.inclusions.obj n)
  multiplication {m n} i := by
    change schemeDualMap (G.inclusions.map i) ≫ schemeDualMap (G.transfer i) =
      p ^ (n - m) • (𝟙 (schemeDual (G.inclusions.obj n)))
    rw [← schemeDualMap_comp, G.multiplication, schemeDualMap_nsmul_id]
  shortExact m n := by
    let i : n ⟶ m + n := homOfLE (Nat.le_add_left n m)
    let j : m ⟶ m + n := homOfLE (Nat.le_add_right m n)
    change CommGroupScheme.AffineFppfShortExact (schemeDualMap (G.transfer i))
      (schemeDualMap (G.inclusions.map j))
    exact hExact (level G m) (level G (m+n)) (level G n) (G.inclusions.map j) (G.transfer i)
      (G.shortExact_of_sum n m (m+n) (Nat.add_comm m n) j i)

theorem integral_dual (D : FiniteDieudonneRealization p k) (h : D.CompatibleWithDual) :
    D.integral.CompatibleWithDual := by
  obtain ⟨hd, e, ha, hn⟩ := h
  let S := dualTower hd
  let A (G : Tower) := D.system G
  let B (G : Tower) := D.system (S G)
  let t (G : Tower) (n : ℕ) : ((B G).M n).X ≃ₗ[W] (((A G).M n).X →ₗ[W] TorsionValues p k) :=
    e (level G n)
  have ht (G : Tower) {m n : ℕ} (i : m ≤ n) (y : ((B G).M n).X) :
      t G m ((B G).res i y) = (t G n y).comp ((A G).up i) :=
    hn (level G n) (level G m) (G.transfer (homOfLE i)) y
  let u (G : Tower) := pairedEquiv (A G) (B G) (t G) (ht G)
  have hu (G : Tower) (y : (B G).sections) (n : ℕ) (x : (A G).sections) :
      e (level G n) ((B G).ev n y) ((A G).ev n x) = residue n (u G y x) :=
    pairedEquiv_ev (A G) (B G) (t G) (ht G) y n x
  refine ⟨S, fun G => Iso.refl G.dualInclusions, u, ?_, ?_⟩
  · intro G
    constructor
    · intro y
      apply LinearMap.ext
      intro x
      change u G ((B G).limit.F y) x = σ (u G y ((A G).limit.V x))
      apply residue_ext
      intro n
      rw [← hu, residue_apply, ← frac_frob]
      apply (ha (level G n) ((B G).ev n y) ((A G).ev n x) _).1
      exact (hu G y n ((A G).limit.V x)).trans (residue_apply n _)
    · intro y
      apply LinearMap.ext
      intro x
      change u G ((B G).limit.V y) x = (σ).symm (u G y ((A G).limit.F x))
      apply residue_ext
      intro n
      rw [← hu, residue_apply, ← frac_frob_inv]
      apply (ha (level G n) ((B G).ev n y) ((A G).ev n x) _).2
      exact (hu G y n ((A G).limit.F x)).trans (residue_apply n _)
  · intro G H f y fDual
    apply LinearMap.ext
    intro x
    change u H ((D.pull fDual).val y) x = u G y ((D.pull f).val x)
    apply residue_ext
    intro n
    rw [← hu, ← hu]
    have hf : fDual.app n = schemeDualMap (f.app n) := by
      change 𝟙 _ ≫ schemeDualMap (f.app n) ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
    change e (level H n) ((D.mapHom (level H n).dual (level G n).dual (fDual.app n)).val
      ((B G).ev n y)) _ = _
    rw [hf, hn]
    rfl

end Langlands.FiniteDieudonneRealization
