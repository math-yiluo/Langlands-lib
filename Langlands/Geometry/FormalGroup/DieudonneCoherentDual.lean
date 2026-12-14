import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement

/-! # Finite Dieudonné duality compatible with Cartier evaluation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

universe u
open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization
open GroupScheme.Cartier.FiniteDual

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)

/-- A specified natural duality that identifies the scheme bidual evaluation
with evaluation of linear functionals. -/
structure CoherentDual (D : FiniteDieudonneRealization p k) where
  e : ∀ T : PG, (D.obj T.dual).X ≃ₗ[W] ((D.obj T).X →ₗ[W] TorsionValues p k)
  adjoint : ∀ (T : PG) (y : (D.obj T.dual).X) (x : (D.obj T).X) (z : L),
      (e T y ((D.obj T).V x) = fractionClass z →
        e T ((D.obj T.dual).F y) x = fractionClass (WittVector.FractionRing.frobenius p k z)) ∧
      (e T y ((D.obj T).F x) = fractionClass z →
        e T ((D.obj T.dual).V y) x = fractionClass ((WittVector.FractionRing.frobenius p k).symm z))
  natural : ∀ (T U : PG) (f : T.G ⟶ U.G) (y : (D.obj T.dual).X),
      e U ((D.mapHom U.dual T.dual (schemeDualMap f)).val y) =
        (e T y).comp (D.mapHom T U f).val
  bidual : ∀ T : PG, ∃ b : T.G ⟶ T.dual.dual.G,
    (∀ (S : Over (Spec (CommRingCat.of k))) (x : S ⟶ T.G.X) (y : S ⟶ T.dual.G.X),
      finiteSchemePairing T.dual.G S (x ≫ b.toMul.hom.hom) y = finiteSchemePairing T.G S y x) ∧
    ∀ (z : (D.obj T.dual.dual).X) (y : (D.obj T.dual).X),
      e T.dual z y = e T y ((D.mapHom T T.dual.dual b).val z)

/-- A skew Cartier morphism gives a skew pairing on the module of the dual.
This formulation also works on finite levels in characteristic two. -/
theorem CoherentDual.skew {D : FiniteDieudonneRealization p k} (c : D.CoherentDual)
    (T : PG) (a : T.G ⟶ T.dual.G)
    (ha : ∀ b : T.G ⟶ T.dual.dual.G,
      (∀ (S : Over (Spec (CommRingCat.of k))) (x : S ⟶ T.G.X) (y : S ⟶ T.dual.G.X),
        finiteSchemePairing T.dual.G S (x ≫ b.toMul.hom.hom) y = finiteSchemePairing T.G S y x) →
      b ≫ schemeDualMap a = -a)
    (x y : (D.obj T.dual).X) :
    c.e T x ((D.mapHom T T.dual a).val y) = -c.e T y ((D.mapHom T T.dual a).val x) := by
  obtain ⟨b, hb, he⟩ := c.bidual T
  have h := DFunLike.congr_fun (c.natural T T.dual a x) y
  have hbmap := D.map_comp T T.dual.dual T.dual b (schemeDualMap a)
  rw [ha b hb, map_neg (D.mapHom T T.dual)] at hbmap
  rw [LinearMap.comp_apply, he, ← LinearMap.comp_apply (D.mapHom T T.dual.dual b).val, ← hbmap] at h
  exact h.symm.trans (map_neg (c.e T y) _)

end Langlands.FiniteDieudonneRealization
