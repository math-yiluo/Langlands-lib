import Langlands.BaseChange.Unitary.SimilitudeCentralizerCoordinates
import Langlands.BaseChange.Unitary.SimilitudeRigidPoint

/-! # Specializing polynomial points of a torus centralizer -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k F K : Type} [Field k] [Field F] [Field K] [IsAlgClosed K]
  [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]

local notation "R" => CommRingCat.of K
local notation "A" => CommAlgCat.of K (Polynomial K)
local notation "D" => CommAlgCat.of K K

omit [IsAlgClosed K] in
private theorem split_eval (I : Type) [Fintype I] (f g : Polynomial K →ₐ[K] K)
    (x : (splitTorus (Spec R) I).affinePoints A) :
    (splitTorus (Spec R) I).affinePointMap (CommAlgCat.ofHom f) x =
      (splitTorus (Spec R) I).affinePointMap (CommAlgCat.ofHom g) x := by
  apply (splitTorus.affineUnitsEquiv I R D).injective
  funext j
  let p := Limits.Pi.π (fun _ : I => (GroupScheme.Gm (Spec R)).toGrp) j
  let u := Gm.affineUnitsEquiv R A ((splitTorus (Spec R) I).affinePointsTarget p A x)
  have he (h : Polynomial K →ₐ[K] K) :
      splitTorus.affineUnitsEquiv I R D ((splitTorus (Spec R) I).affinePointMap
        (CommAlgCat.ofHom h) x) j = Units.map h.toRingHom.toMonoidHom u := by
    have e := Gm.affineUnitsEquiv_naturality R (CommAlgCat.ofHom h : A ⟶ D)
      ((splitTorus (Spec R) I).affinePointsTarget p A x)
    rw [affinePointMap_apply, affinePointsTarget_apply, ← Category.assoc] at e
    exact e
  rw [he, he]
  apply Units.ext
  change f u.val = g u.val
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ha]
  exact (f.commutes a).trans (g.commutes a).symm

private theorem torus_eval {T : GroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T)
    (f g : Polynomial K →ₐ[K] K) (x : T.affinePoints (CommAlgCat.of F (Polynomial K))) :
    T.affinePointMap (CommAlgCat.ofHom (f.restrictScalars F)) x =
      T.affinePointMap (CommAlgCat.ofHom (g.restrictScalars F)) x := by
  let t := (GroupScheme.baseChange (Spec.algebraMap F K)).obj T
  have hs : IsSplitTorus t :=
    (hT.baseChange (K := K)).isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨I, hI, ⟨u⟩⟩ := hs
  let := Fintype.ofFinite I
  let w : t.affinePoints D ≃* (splitTorus (Spec R) I).affinePoints D :=
    ((yonedaGrp.mapIso u).app (op ((algSpec R).obj (op D)))).groupIsoToMulEquiv
  apply (affinePointsBaseChangeMulEquiv F K K T).injective
  rw [← affinePointsBaseChangeMulEquiv_naturality, ← affinePointsBaseChangeMulEquiv_naturality]
  apply w.injective
  let v := affinePointsBaseChangeMulEquiv F K (Polynomial K) T x
  change t.affinePointsTarget u.hom D (t.affinePointMap (CommAlgCat.ofHom f) v) =
    t.affinePointsTarget u.hom D (t.affinePointMap (CommAlgCat.ofHom g) v)
  rw [← MonoidHom.comp_apply, ← affinePointsTarget_naturality, MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (t.affinePointsTarget u.hom D), ← affinePointsTarget_naturality,
    MonoidHom.comp_apply]
  exact split_eval I f g _

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Every polynomial point commuting with the constant extension of `x`
has equal specializations under any two evaluations. -/
def SimilitudePolynomialRigidity (K : Type) [Field K] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] (x : G.affinePoints (CommAlgCat.of k F)) : Prop :=
  ∀ y : G.affinePoints (CommAlgCat.of k (Polynomial K)),
    Commute y (G.affinePointMap (CommAlgCat.ofHom
      ((Algebra.ofId F (Polynomial K)).restrictScalars k)) x) →
    ∀ f g : Polynomial K →ₐ[K] K,
      G.affinePointMap (CommAlgCat.ofHom (f.restrictScalars k)) y =
        G.affinePointMap (CommAlgCat.ofHom (g.restrictScalars k)) y

/-- A torus centralizer implies polynomial rigidity over any algebraically
closed extension of the field of definition. -/
theorem similitudePolynomialRigidity_of_torus {x : G.affinePoints (CommAlgCat.of k F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G x) t) :
    SimilitudePolynomialRigidity K x := by
  intro y hy f g
  let e := affinePointsBaseChangeMulEquiv k F (Polynomial K) G
  let P := CommAlgCat.of F (Polynomial K)
  let Q := CommAlgCat.of F K
  have hmem : e y ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range := by
    rw [ht.2.2 P, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
      affinePointsBaseChangeMulEquiv_naturality k F F (Polynomial K) G (Algebra.ofId F (Polynomial K))]
    exact (hy.map e).eq
  obtain ⟨z, hz⟩ := hmem
  apply (affinePointsBaseChangeMulEquiv k F K G).injective
  refine (affinePointsBaseChangeMulEquiv_naturality k F (Polynomial K) K G
    (f.restrictScalars F) y).symm.trans (Eq.trans ?_
      (affinePointsBaseChangeMulEquiv_naturality k F (Polynomial K) K G (g.restrictScalars F) y))
  dsimp only [e] at hz
  rw [← hz, ← MonoidHom.comp_apply, affinePointsTarget_naturality, MonoidHom.comp_apply]
  rw [torus_eval ht.1 f g z, ← MonoidHom.comp_apply, ← affinePointsTarget_naturality,
    MonoidHom.comp_apply]

end Langlands.BaseChange.Unitary
