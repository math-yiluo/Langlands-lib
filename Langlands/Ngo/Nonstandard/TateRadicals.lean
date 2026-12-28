import Langlands.Ngo.Nonstandard.TateCoordinates

/-! # Identifying abelian Tate quotients by the radicals of two fibre forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits hiding kernel
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry CommGroupScheme AbelianScheme

private theorem quotient_coordinates {F D V W : Type*} [Field F]
    [AddCommGroup D] [Module F D] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {a : D →ₗ[F] V} {q : D →ₗ[F] W} (ha : Function.Surjective a) (hq : Function.Surjective q)
    (h : LinearMap.ker a = LinearMap.ker q) :
    ∃ l : V ≃ₗ[F] W, q = l.toLinearMap.comp a := by
  let f := a.liftOfSurjective ha ⟨q, h.le⟩
  let g := q.liftOfSurjective hq ⟨a, h.ge⟩
  have hf (x) : f (a x) = q x := LinearMap.equivOfSurjective_apply ha h.le
  have hg (x) : g (q x) = a x := LinearMap.equivOfSurjective_apply hq h.ge
  have hl : Function.LeftInverse g f := by
    intro v
    obtain ⟨x, rfl⟩ := ha v
    rw [hf, hg]
  have hr : Function.RightInverse g f := by
    intro w
    obtain ⟨x, rfl⟩ := hq w
    rw [hg, hf]
  exact ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext hr) (LinearMap.ext hl),
    LinearMap.ext fun x => (hf x).symm⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type (u+1)}
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

/-- A surjection killing exactly the radical of a polarized Tate space
identifies its target with the Tate space of the Chevalley quotient. -/
theorem tateCoordinates_of_radical {k : Type u} [Field k] [IsAlgClosed k] (hk : (ℓ : k) ≠ 0)
    {G : CommGroupScheme (Spec (.of k))} {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hc : ConnectedSpace G.X.left) {A : AbelianScheme (Spec (.of k))}
    {a : G ⟶ A.toCommGroupScheme} (ha : IsGeometricChevalleyQuotient G A a)
    {U : LinearMap.BilinForm (PadicAlgCl ℓ) W} {q : W →ₗ[PadicAlgCl ℓ] V}
    (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] W)
    (hp : IsTatePolarizationAt ℓ A a (U.compl₁₂ e.toLinearMap e.toLinearMap))
    (hq : Function.Surjective q) (hkq : LinearMap.ker U = LinearMap.ker q) :
    ∃ l : A.toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] V,
      q.comp e.toLinearMap = l.toLinearMap.comp (tateSpaceMap ℓ a) := by
  obtain ⟨m, hm⟩ := exists_hasRelativeDimension_of_field A
  obtain ⟨-, he, hs, -⟩ := geometricChevalleyTate k ℓ hk G d hd hc A m hm a ha
  refine quotient_coordinates hs (hq.comp e.surjective) ?_
  rw [LinearMap.exact_iff.mp he, ← hp.2]
  ext x
  change _ ↔ q (e x) = 0
  rw [← LinearMap.mem_ker, ← hkq, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := e.surjective w
    exact DFunLike.congr_fun h z
  · intro h
    apply LinearMap.ext
    intro z
    change U (e x) (e z) = 0
    rw [h]
    rfl

attribute [local instance 30000] adicDerived

variable {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {x y : X} {s t : Y} {N : Modules ℓ Y} {T : Modules ℓ X}

/-- One alternating coefficient pairing at two points models the geometric
polarizations, with the prescribed quotient kernels as radicals. -/
def HasPolarizedTatePair (N : Modules ℓ Y) (s t : Y)
    (q : (fiber ℓ Y t).obj N →ₗ[PadicAlgCl ℓ] V)
    (r : (fiber ℓ Y s).obj N →ₗ[PadicAlgCl ℓ] W) : Prop :=
  ∃ (P : CommGroupScheme Y) (d : ℕ),
    SmoothOfRelativeDimension d P.X.hom ∧ GeometricallyConnected P.X.hom ∧
    (ℓ : AlgebraicClosure (Y.residueField t)) ≠ 0 ∧ (ℓ : AlgebraicClosure (Y.residueField s)) ≠ 0 ∧
    let G := (CommGroupScheme.baseChange (GroupScheme.geometricPoint Y t)).obj P
    let H := (CommGroupScheme.baseChange (GroupScheme.geometricPoint Y s)).obj P
    ∃ (A : AbelianScheme (Spec (.of (AlgebraicClosure (Y.residueField t)))))
      (a : G ⟶ A.toCommGroupScheme)
      (D : AbelianScheme (Spec (.of (AlgebraicClosure (Y.residueField s)))))
      (b : H ⟶ D.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A a ∧ IsGeometricChevalleyQuotient H D b ∧
    ∃ (p : CondensedQbarPairing ℓ Y N), IsAlternatingCoefficientPairing ℓ Y N p ∧
    ∃ U Z, IsGeometricFiberPairing ℓ Y N p t U ∧ IsGeometricFiberPairing ℓ Y N p s Z ∧
    ∃ (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ Y t).obj N)
      (e' : H.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ Y s).obj N),
      IsTatePolarizationAt ℓ A a (U.compl₁₂ e.toLinearMap e.toLinearMap) ∧
      IsTatePolarizationAt ℓ D b (Z.compl₁₂ e'.toLinearMap e'.toLinearMap) ∧
      LinearMap.ker U = LinearMap.ker q ∧ LinearMap.ker Z = LinearMap.ker r

/-- Recover both quotient coordinates and assemble the chart with the
specified residue and intermediate extension comparisons. -/
theorem HasPolarizedTatePair.chart {B : ℤ → Heart ℓ X} {m : ℤ}
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}
    {α : fiber ℓ Y t ⟶ fiber ℓ Y s} {φ : ResidueGalois Y s →* ResidueGalois X y}
    (i : (fiber ℓ Y t).obj N ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
    (j : (fiber ℓ Y s).obj N ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    (pair : HasPolarizedTatePair N s t (q.comp i.toLinearMap) (r.comp j.toLinearMap))
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (act : ∀ g z, j (residueRepresentation s N g z) = residueRepresentation y T (φ g) (j z))
    (caps : ∃ β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T, q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
        ((r.comp j.toLinearMap).comp ((α.app N).hom.comp (i.symm.toLinearMap.comp β)))) :
    HasPolarizedTateChart B x y m q r s t α := by
  obtain ⟨P, d, hd, hc, ht, hs, A, a, D, b, ha, hb, p, hp, U, Z, hU, hZ, e, e', h₁, h₂,
    hq', hr'⟩ := pair
  have hsmooth (z : Y) : SmoothOfRelativeDimension d
      ((CommGroupScheme.baseChange (GroupScheme.geometricPoint Y z)).obj P).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd P.X.hom (GroupScheme.geometricPoint Y z)))
  have hconn (z : Y) : ConnectedSpace
      ((CommGroupScheme.baseChange (GroupScheme.geometricPoint Y z)).obj P).X.left :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := P.X.hom))
      _ (GroupScheme.geometricPoint Y z)
  obtain ⟨l, hl⟩ := tateCoordinates_of_radical ht (hsmooth t) (hconn t) ha e h₁
    (hq.comp i.surjective) hq'
  obtain ⟨n, hn⟩ := tateCoordinates_of_radical hs (hsmooth s) (hconn s) hb e' h₂
    (hr.comp j.surjective) hr'
  exact ⟨φ, P, d, hd, hc, ht, hs, A, a, D, b, ha, hb, N, p, hp, U, Z, hU, hZ, e, e',
    h₁, h₂, i, j, l, n, hl, hn, act, caps⟩

end Langlands.Ngo.Nonstandard
