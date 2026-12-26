import Langlands.Ngo.Nonstandard.PointedGerms
import Langlands.Ngo.Support.StrictLocalTateSplittingProof

/-! # Abelian quotient coordinates for strict local specialization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

section Coordinates

variable {F Γ V W A B A' B' : Type*} [Field F] [Group Γ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup A'] [Module F A'] [AddCommGroup B'] [Module F B']
    {q : V →ₗ[F] A} {r : W →ₗ[F] B} {σ : V →ₗ[F] W} {ρ : Γ → Module.End F W}

/-- Transport the quotient action to the coordinates of the abelian stalk. -/
def tateConjugate (f : B ≃ₗ[F] B') (τ : Representation F Γ B) : Representation F Γ B' :=
  (f.conjAlgEquiv F).toMonoidHom.comp τ

lemma tateConjugate_apply (f : B ≃ₗ[F] B') (τ : Representation F Γ B) (g : Γ) (x : B') :
    tateConjugate f τ g x = f (τ g (f.symm x)) := rfl

private lemma descend_back (f : B ≃ₗ[F] B') (τ : Representation F Γ B')
    (ht : ∀ g x, (f.toLinearMap.comp r) (ρ g x) = τ g ((f.toLinearMap.comp r) x))
    (g : Γ) (x : W) : r (ρ g x) = tateConjugate f.symm τ g (r x) := by
  apply f.injective
  change f (r (ρ g x)) = f (f.symm (τ g (f (r x))))
  rw [f.apply_symm_apply]
  exact ht g x

/-- Both quotient spaces may change, possibly to a different universe.
The linear map between the full Tate spaces is unchanged. -/
theorem fixedSplitTateImage_congr (h : HasFixedSplitTateImage q r σ ρ)
    (e : A ≃ₗ[F] A') (f : B ≃ₗ[F] B') :
    HasFixedSplitTateImage (e.toLinearMap.comp q) (f.toLinearMap.comp r) σ ρ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨β, hβ⟩ := h.1
    refine ⟨β.comp e.symm.toLinearMap, ?_⟩
    have section_eq (a : A) : q (β a) = a := DFunLike.congr_fun hβ a
    ext a
    change e (q (β (e.symm a))) = a
    rw [section_eq, e.apply_symm_apply]
  · obtain ⟨τ, ht, hu⟩ := h.2.1
    refine ⟨tateConjugate f τ, ?_, ?_⟩
    · intro g x
      change f (r (ρ g x)) = f (τ g (f.symm (f (r x))))
      rw [f.symm_apply_apply, ht]
    · intro τ' ht'
      have eq := hu _ (descend_back f τ' ht')
      rw [← eq]
      apply MonoidHom.ext
      intro g
      ext x
      change τ' g x = f (f.symm (τ' g (f (f.symm x))))
      rw [f.apply_symm_apply, f.apply_symm_apply]
  · intro τ ht β hβ i
    have section_eq (a : A') : e (q (β a)) = a := DFunLike.congr_fun hβ a
    have hβ' : q.comp (β.comp e.toLinearMap) = LinearMap.id := by
      ext a
      exact e.injective (section_eq (e a))
    let m := (r.comp σ).comp (β.comp e.toLinearMap)
    have hi (a : A) : i (e a) = f (m a) := rfl
    obtain ⟨hinj, hfix, U, hU, hstable⟩ := h.2.2 _ (descend_back f τ ht) _ hβ'
    have heq (g : Γ) (x : B) : τ g (f x) = f (tateConjugate f.symm τ g x) :=
      (f.apply_symm_apply _).symm
    refine ⟨?_, ?_, U.map f.toLinearMap, ?_, ?_⟩
    · intro x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [hi, hi]
      exact fun hxy => congrArg e (hinj (f.injective hxy))
    · intro g x
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [hi, heq]
      exact congrArg f (hfix g x)
    · have he : LinearMap.range i = (LinearMap.range m).map f.toLinearMap := by
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          obtain ⟨a, rfl⟩ := e.surjective a
          exact ⟨m a, ⟨a, rfl⟩, (hi a).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨e a, hi a⟩
      rw [he]
      exact Submodule.isCompl_map f hU
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, hstable g x hx, (heq g x).symm⟩

end Coordinates

section Local

open IsLocalRing CommGroupScheme AbelianScheme
attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {x y : X} {T : Modules ℓ X} {B : ℤ → Heart ℓ X} {m : ℤ}
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}

/-- In local fibre coordinates, the two changes of basis in the middle
of the specialized cap cancel. -/
theorem HasLocalTateCaps.of_coordinates {Γ : Type u} [Group Γ]
    {G H A D : Type u} [AddCommGroup G] [Module (PadicAlgCl ℓ) G]
    [AddCommGroup H] [Module (PadicAlgCl ℓ) H] [AddCommGroup A] [Module (PadicAlgCl ℓ) A]
    [AddCommGroup D] [Module (PadicAlgCl ℓ) D]
    {S S' : Type (u+1)} [AddCommGroup S] [Module (PadicAlgCl ℓ) S]
    [AddCommGroup S'] [Module (PadicAlgCl ℓ) S']
    {a : G →ₗ[PadicAlgCl ℓ] A} {b : H →ₗ[PadicAlgCl ℓ] D}
    (φ : Γ →* ResidueGalois X y) (α : S →ₗ[PadicAlgCl ℓ] S')
    (π : Representation (PadicAlgCl ℓ) Γ S')
    (e : G ≃ₗ[PadicAlgCl ℓ] S) (e' : H ≃ₗ[PadicAlgCl ℓ] S')
    (i : S ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
    (j : S' ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    (l : A ≃ₗ[PadicAlgCl ℓ] V) (n : D ≃ₗ[PadicAlgCl ℓ] W)
    (htate : HasFixedSplitTateImage a b (e'.symm.toLinearMap.comp (α.comp e.toLinearMap))
      (fun g => e'.symm.conj (π g)))
    (hq : q.comp (e.trans i).toLinearMap = l.toLinearMap.comp a)
    (hr : r.comp (e'.trans j).toLinearMap = n.toLinearMap.comp b)
    (hj : ∀ g z, j (π g z) = residueRepresentation y T (φ g) (j z))
    (β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T) (hβ : q.comp β = LinearMap.id)
    (caps : HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
      ((r.comp j.toLinearMap).comp (α.comp (i.symm.toLinearMap.comp β)))) :
    HasLocalTateCaps.{u,u} B x y m q r := by
  let σ := e'.symm.toLinearMap.comp (α.comp e.toLinearMap)
  let ρ := fun g => e'.symm.conj (π g)
  let γ := (e.trans i).symm.toLinearMap.comp β
  refine ⟨_, inferInstance, φ, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    e.trans i, e'.trans j, σ, ρ, γ, ?_, ?_, ?_, ?_⟩
  · rw [hq, hr]
    exact fixedSplitTateImage_congr htate l n
  · intro g z
    change j (e' (e'.symm (π g (e' z)))) =
      residueRepresentation y T (φ g) (j (e' z))
    rw [e'.apply_symm_apply, hj]
  · ext v
    change q (e.trans i ((e.trans i).symm (β v))) = v
    rw [LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hβ v
  · have eq : ((r.comp (e'.trans j).toLinearMap).comp σ).comp γ =
        (r.comp j.toLinearMap).comp (α.comp (i.symm.toLinearMap.comp β)) := by
      ext v
      change r (j (e' (e'.symm (α (e (e.symm (i.symm (β v)))))))) =
        r (j (α (i.symm (β v))))
      rw [e.apply_symm_apply, e'.apply_symm_apply]
    rw [eq]
    exact caps

/-- Geometric data comparing the two abelian quotient maps with Chevalley
quotients over the local chart. The lift and the common intermediate
extension are expressed in the original stalk coordinates. -/
def HasPolarizedTateChart (B : ℤ → Heart ℓ X) (x y : X) (m : ℤ)
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V)
    (r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W)
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y] (s t : Y)
    (α : fiber ℓ Y t ⟶ fiber ℓ Y s) : Prop :=
  ∃ (φ : ResidueGalois Y s →* ResidueGalois X y) (P : CommGroupScheme Y) (d : ℕ),
    SmoothOfRelativeDimension d P.X.hom ∧ GeometricallyConnected P.X.hom ∧
    (ℓ : AlgebraicClosure (Y.residueField t)) ≠ 0 ∧ (ℓ : AlgebraicClosure (Y.residueField s)) ≠ 0 ∧
    let G := (CommGroupScheme.baseChange (GroupScheme.geometricPoint Y t)).obj P
    let H := (CommGroupScheme.baseChange (GroupScheme.geometricPoint Y s)).obj P
    ∃ (A : AbelianScheme (Spec (.of (AlgebraicClosure (Y.residueField t)))))
      (a : G ⟶ A.toCommGroupScheme)
      (D : AbelianScheme (Spec (.of (AlgebraicClosure (Y.residueField s)))))
      (b : H ⟶ D.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A a ∧ IsGeometricChevalleyQuotient H D b ∧
    ∃ (N : Modules ℓ Y) (p : CondensedQbarPairing ℓ Y N), IsAlternatingCoefficientPairing ℓ Y N p ∧
    ∃ U Z, IsGeometricFiberPairing ℓ Y N p t U ∧ IsGeometricFiberPairing ℓ Y N p s Z ∧
    ∃ (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ Y t).obj N)
      (e' : H.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ Y s).obj N),
      IsTatePolarizationAt ℓ A a (U.compl₁₂ e.toLinearMap e.toLinearMap) ∧
      IsTatePolarizationAt ℓ D b (Z.compl₁₂ e'.toLinearMap e'.toLinearMap) ∧
    ∃ (i : (fiber ℓ Y t).obj N ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
      (j : (fiber ℓ Y s).obj N ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
      (l : A.toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] V)
      (n : D.toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] W),
      q.comp (e.trans i).toLinearMap = l.toLinearMap.comp (tateSpaceMap ℓ a) ∧
      r.comp (e'.trans j).toLinearMap = n.toLinearMap.comp (tateSpaceMap ℓ b) ∧
      (∀ g z, j (residueRepresentation s N g z) = residueRepresentation y T (φ g) (j z)) ∧
    ∃ β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T, q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
        ((r.comp j.toLinearMap).comp ((α.app N).hom.comp (i.symm.toLinearMap.comp β)))

/-- Apply the fixed splitting to the local data and transport to stalks. -/
theorem HasPolarizedTateChart.localCaps {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    {s t : Y} {α : fiber ℓ Y t ⟶ fiber ℓ Y s}
    (chart : HasPolarizedTateChart B x y m q r s t α)
    (spl : SplitsAbelianTateFibers ℓ Y s t α) : HasLocalTateCaps.{u,u} B x y m q r := by
  obtain ⟨φ, P, d, hd, hc, ht, hs, A, a, D, b, ha, hb, N, p, hp, U, Z, hU, hZ, e, e',
    h₁, h₂, i, j, l, n, hq, hr, hj, β, hβ, caps⟩ := chart
  have htate := spl P d hd hc ht hs A a D b ha hb N p hp U Z hU hZ e e' h₁ h₂
    _ (residueRepresentation_isAction s N)
  exact HasLocalTateCaps.of_coordinates φ (α.app N).hom (residueRepresentation s N)
    e e' i j l n htate hq hr hj β hβ caps

/-- A strictly henselian base supplies a specialization by sections
that works for every polarized comparison on the chart. -/
theorem HasLocalTateCaps.of_strict {R : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (s : Spec (.of R)) :
    let Y := Spec (.of R)
    let t := closedPoint R
    ∃ (f : residueProEtalePoint Y s ⟶ residueProEtalePoint Y t)
      (α : fiber ℓ Y t ⟶ fiber ℓ Y s), IsSectionSpecialization Y s t f ∧
      TransportsGeometricGerms ℓ Y s t f α ∧
      (HasPolarizedTateChart B x y m q r s t α → HasLocalTateCaps.{u,u} B x y m q r) := by
  obtain ⟨f, α, hf, hα, spl⟩ := strictLocalTateSplitting ℓ R s
  exact ⟨f, α, hf, hα, fun chart => chart.localCaps spl⟩

end Local
end Langlands.Ngo.Nonstandard
