import Langlands.Ngo.Nonstandard.GenericColumns
import Langlands.Ngo.Nonstandard.AmbientColumns

/-! # Derived cap action through a generic stalk of the local scheme -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    {x y : X} {o t : Y} {H A C : Db ℓ X}
    {g : Y ⟶ X}
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o}
    {θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t}
    {α : fiber ℓ Y o ⟶ fiber ℓ Y t}
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o}
variable {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {k : ℤ} {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {e' : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {r : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W}
    {a : ∀ i, (P i).obj⟦-i⟧ ⟶ C} {b : ∀ i, C ⟶ (P i).obj⟦-i⟧}
    {μ : H ⊗ A ⟶ A}

/-- Use the dimension of the closure inside the entire local scheme to
normalize all columns. The generic endomorphism test is on their sum. -/
def HasGenericColumns (B : ℤ → Heart ℓ X) (k : ℤ) (g : Y ⟶ X) (t : Y) : Prop :=
  ∃ (d : ℕ) (n : ℤ), topologicalKrullDim (closure ({t} : Set Y)) = (d : ℕ∞) ∧
    -k + n = -(d : ℤ) ∧ ∃ (R : Heart ℓ Y) (K : ℤ → Heart ℓ Y) (p : ∀ i, Retract (K i) R),
      IsColumnSum p ∧ HasGenericEndomorphisms R t (-k + n) ∧
      ∀ i, Nonempty ((K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))

/-- The generic and special actions come from one endomorphism of the local sum. -/
theorem HasGenericColumns.compare (data : HasGenericColumns B k g t)
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y))
    (lift : derivedCap.HasCapLiftsAt ℓ Y o) (hα : TransportsGeometricGerms ℓ Y t o f α)
    (ht : capSections.PreservesTensors θ) (ht' : capSections.PreservesTensors θ')
    {φ : ResidueGalois Y t →* ResidueGalois X y} (act : RespectsResidue g θ' φ) :
    ∃ β : V →ₗ[PadicAlgCl ℓ] stalkSpace ℓ H x (-1), q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y (-k) ((rowResidueRepresentation y (-k) B).comp φ)
        ((r.comp (capClassTransport g H θ θ' α)).comp β) := by
  obtain ⟨_, n, _, _, R, K, p, sum, full, cmp⟩ := data
  let δ := fun i => (cmp i).some
  let G := heartStalk ℓ t (-k + n)
  let E := pullColumnEquiv g δ θ' k (Iso.refl G)
  let C₀ (m : ℤ) := ∀ i, (heartStalk ℓ o (m + n)).obj (K i) ≃ₗ[PadicAlgCl ℓ]
    stalkSpace ℓ (B i).obj x m
  let neg : ℤ ≃ ℤ := Equiv.neg ℤ
  let L : ∀ l, C₀ (neg l) := fun l => pullColumnEquiv g δ θ l (Iso.refl _)
  let S := Equiv.piCongrLeft C₀ neg L
  have hS (l : ℤ) : S (-l) = L l := Equiv.piCongrLeft_apply_apply C₀ neg L l
  obtain ⟨β, right, mem⟩ := exists_linear_cap_lift q (derivedCap μ x) lifts
  refine ⟨β, right, HasIntermediateCaps.of_generic (n := n) (sum.coordinates G E)
    (fun m => sum.coordinates (heartStalk ℓ o (m + n)) (S m)) full ?_ ?_⟩
  · exact sum.realizes (B := B) (m := -k) (𝟭 _) t (-k + n) φ E
      (fun σ => ⟨σ, fun i z => act.column δ k i σ z⟩)
  intro v
  obtain ⟨u, hu, hu'⟩ := lift.common g H θ θ' hα (β v)
  let w := capClassTransport g H θ θ' α (β v)
  let v' := pullColumnEntry c s a b g δ (capGenerator ℓ (pullCapAction ℓ g μ) u)
  obtain ⟨b', col⟩ := sum.exists_end v'
  refine ⟨b', ?_, ?_⟩
  · intro z
    exact (sum.coordinates_end G E col _
      (HasColumnValues.of_pull c s a b g δ θ' coord' (Iso.refl G) ht' μ w u hu') z).trans
        (kill.cap lifts' inc' block' w _).symm
  · intro m
    obtain ⟨l, rfl⟩ : ∃ l : ℤ, m = -l := ⟨-m, (neg_neg m).symm⟩
    intro z
    rw [hS l]
    refine (sum.coordinates_end (heartStalk ℓ o (-l + n)) (L l) col _
      (HasColumnValues.of_pull c s a b g δ θ coord (Iso.refl _) ht μ (β v) u hu) z).trans ?_
    have eq : q (β v) = v := DFunLike.congr_fun right v
    exact (capLiftSpace_block inc block (mem v) l _).trans (by rw [eq]; rfl)

/-- Compare the local action with the ambient Tate coordinates along
any chart admitting the indicated section specialization and cap lifts. -/
theorem HasGenericColumns.ambientGenericCaps
    (cols : HasGenericColumns B k g t)
    (hx : g o = x) (hy : g t = y)
    (ho : (g.residueFieldMap o).hom.IsIntegral) (ht : (g.residueFieldMap t).hom.IsIntegral)
    (lift : derivedCap.HasCapLiftsAt ℓ Y o) (sec : ∃ f, IsSectionSpecialization Y t o f)
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)} {d : ℕ}
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω) (hq : IsTateCoordinate ω d x q)
    (hr : IsTateCoordinate ω d y r)
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasLocalTateCaps.{u,u} B x y (-k) q r := by
  obtain ⟨θ, _, hθ, _⟩ := exists_liftComparison g ℓ hx ho
  obtain ⟨θ', φ, hθ', act⟩ := exists_liftComparison g ℓ hy ht
  obtain ⟨f, α, _, hα, fixed⟩ := FiberGalois.specialize ℓ t o sec
  have fixed' := hθ.fixed hθ' act hα fixed
  refine HasLocalTateCaps.of_ambient hω hq hr fixed' ?_
  rw [← capClassTransport_eq H]
  exact cols.compare coord coord' lifts lifts' inc inc' block block' kill
    lift hα hθ.pulls.tensors hθ'.pulls.tensors act

open IsLocalRing

/-- A strictly henselian local scheme with integral residue extensions at both points. -/
def HasStrictGenericColumns (B : ℤ → Heart ℓ X) (x y : X) (k : ℤ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (t : Spec (.of R))
    (g : Spec (.of R) ⟶ X), g (closedPoint R) = x ∧ g t = y ∧
    (g.residueFieldMap (closedPoint R)).hom.IsIntegral ∧
    (g.residueFieldMap t).hom.IsIntegral ∧ HasGenericColumns B k g t

/-- Specialize on a strict local base and apply the ambient polarization to
the resulting fixed transport. -/
theorem HasStrictGenericColumns.localCaps (data : HasStrictGenericColumns B x y k)
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)} {d : ℕ}
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω) (hq : IsTateCoordinate ω d x q)
    (hr : IsTateCoordinate ω d y r)
    (strict : StrictLocalCapStatement.{u})
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasLocalTateCaps.{u,u} B x y (-k) q r := by
  obtain ⟨R, _, _, _, t, g, hx, hy, ho, ht, cols⟩ := data
  exact cols.ambientGenericCaps hx hy ho ht (derivedCap.HasCapLiftsAt.strict strict ℓ R)
    (FiberGalois.section_specialization R t (closedPoint R) rfl) hω hq hr coord coord'
    lifts lifts' inc inc' block block' kill

end Langlands.Ngo.Nonstandard
