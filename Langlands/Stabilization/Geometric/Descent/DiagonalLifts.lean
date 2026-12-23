import Langlands.Stabilization.Geometric.Descent.RationalDiagonal
import Langlands.Stabilization.Geometric.Descent.RationalLabelTransport
import Langlands.Stabilization.Geometric.Descent.LocalLifts

/-! # Localization of rational conjugators through a central extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) (S : Finset (Place F)) (i : G.Index)
    (s : (G.component i).points)

private theorem heq_map {K : Type u} [Field K]
    {X Y : GroupScheme (Spec (CommRingCat.of K))} (h : X = Y) (x : rationalPoints X)
    (y : rationalPoints Y) (he : rationalPoints.map (eqToHom h) x = y) : HEq x y := by
  subst Y
  have hxy : x = y := by simpa [rationalPoints.map_apply] using he
  exact heq_of_eq hxy

private theorem heq_tuple {j k : Q.Indices S} (hj : j = k)
    (x : Q.ComponentPoints S j) (y : Q.ComponentPoints S k) (h : ∀ v, HEq (x v) (y v)) :
    HEq x y := by
  subst k
  exact heq_of_eq (funext fun v => eq_of_heq (h v))

/-- The projection of the diagonal tuple of a rational point. -/
def quotientAt : Q.ComponentPoints S (q.indicesAt S (G.indices S i)) :=
  q.pointsAt S (G.indices S i) (G.rationalAt S i s)

theorem quotientAt_eq :
    (⟨q.indicesAt S (G.indices S i), q.quotientAt S i s⟩ : Q.Points S) =
      ⟨Q.indices S (q.index i), Q.rationalAt S (q.index i) (rationalPoints.map (q.map i) s)⟩ := by
  apply Sigma.ext (q.indicesAt_indices S i)
  apply heq_tuple S (q.indicesAt_indices S i)
  intro v
  obtain ⟨e, he⟩ := q.localizes v.val i
  apply heq_map (congrArg (fun j => ((Q.localGroup v.val).component j).G) e)
  change rationalPoints.map _ (rationalPoints.map ((q.localExtension v.val).map _)
    (rationalPoints.map ((G.localization v.val).component i).iso.hom
      (rationalExtend F (AtPlace F v.val) _ s))) =
    rationalPoints.map ((Q.localization v.val).component (q.index i)).iso.hom
      (rationalExtend F (AtPlace F v.val) _ (rationalPoints.map (q.map i) s))
  rw [rationalExtend_map]
  have he' := congrArg (fun f => rationalPoints.map f (rationalExtend F (AtPlace F v.val) _ s)) he
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using he'

/-- The rational diagonal in the components selected by the original lift. -/
def diagonalComponent : RationalComponents (Q.component (q.index i)).reductive
    (rationalPoints.map (q.map i) s) →* LocalRationalComponents (q.quotientAt S i s) :=
  rationalDiagonalAt Q S (q.index i) (rationalPoints.map (q.map i) s)
    ⟨q.indicesAt S (G.indices S i), q.quotientAt S i s⟩ (q.quotientAt_eq S i s)

private theorem diagonal_representative (j : Q.Index) (x : (Q.component j).points)
    (c : rationalPoints (fullCentralizer (Q.component j).reductive x).group)
    (p : Q.Points S) (hp : p = ⟨Q.indices S j, Q.rationalAt S j x⟩)
    (y : Q.ComponentPoints S p.1)
    (hy : (⟨p.1, y⟩ : Q.Points S) = ⟨Q.indices S j,
      Q.rationalAt S j (rationalPoints.map (fullCentralizer (Q.component j).reductive x).hom c)⟩) :
    ∃ b, localCentralizerInclusion p.2 b = y ∧ localComponentProjection p.2 b =
      rationalDiagonalAt Q S j x p hp (rationalComponentProjection _ c) := by
  subst p
  obtain rfl := Sigma.mk.inj_iff.mp hy |>.2 |> eq_of_heq
  exact ⟨centralizerDiagonal Q S j x c, centralizerDiagonal_inclusion Q S j x c,
    (rationalDiagonal_projection Q S j x c).symm⟩

theorem localLift_of_projectsTo (g : (G.component i).points)
    (a : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s))
    (hg : (q.toCentralExtension.componentQuotient i).ProjectsTo s g a) :
    ∃ b : localLifts q (q.quotientAt S i s), b.val = G.rationalAt S i g ∧
      localLiftProjection q (q.quotientAt S i s) b = q.diagonalComponent S i s a := by
  obtain ⟨c, hc, rfl⟩ := hg
  have he := q.quotientAt_eq S i g
  rw [hc] at he
  obtain ⟨b, hb, hb'⟩ := diagonal_representative S (q.index i) (rationalPoints.map (q.map i) s)
    c ⟨q.indicesAt S (G.indices S i), q.quotientAt S i s⟩ (q.quotientAt_eq S i s)
    (q.quotientAt S i g) he
  let l : localLifts q (q.quotientAt S i s) := ⟨G.rationalAt S i g, b, hb⟩
  have hl : localLiftMap q (q.quotientAt S i s) l = b :=
    localCentralizerInclusion_injective _ ((localLiftMap_spec _ _ l).trans hb.symm)
  refine ⟨l, rfl, ?_⟩
  rw [localLiftProjection, MonoidHom.comp_apply, hl]
  exact hb'

end GlobalCentralExtension
end Langlands.Stabilization.Geometric
