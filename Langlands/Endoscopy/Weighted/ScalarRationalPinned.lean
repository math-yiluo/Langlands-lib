import Langlands.Endoscopy.Weighted.ScalarCartan
import Langlands.Endoscopy.Weighted.ScalarLevi
import Langlands.Endoscopy.Weighted.GeometricClassDescent
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative

/-! # Rational conjugacy of extended pinned representatives -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct ValuativeRel

namespace Langlands.Endoscopy.Weighted
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace ScalarPinning

private theorem base_kernel {k l : Type u} [Field k] [Field l] [Algebra k l]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (x : Additive (lieKernel G k)) :
    kernelBaseChangeLinearEquiv k l G l ((kernelFieldExtension (K := l) G).toAdditive x) =
      lieKernelMapLinear G (Algebra.ofId k l) x :=
  congrArg Additive.ofMul ((kernelBaseChangeEquiv k l G l).apply_symm_apply _)

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "GK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "GE" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) G

private theorem extend_scalar (y : RationalLie.Space G) :
    kernelBaseChangeLinearEquiv F K G L
      (GeometricLie.extend L (GK) (targetMapLinear (𝟙 (GK)) K
        ((kernelFieldExtension (K := K) G).toAdditive y))).val =
      (GeometricLie.extend L G y).val := by
  rw [targetMapLinear_id, LinearMap.id_apply]
  change kernelBaseChangeLinearEquiv F K G L (lieKernelMapLinear (GK) (Algebra.ofId K L)
    ((kernelFieldExtension (K := K) G).toAdditive y)) = _
  have h : kernelBaseChangeLinearEquiv F K G K
      ((kernelFieldExtension (K := K) G).toAdditive y) = (GeometricLie.extend K G y).val :=
    congrArg Additive.ofMul ((kernelBaseChangeEquiv F K G K).apply_symm_apply _)
  rw [kernelBaseChangeLinearEquiv_naturality, h]
  exact GeometricLie.extend_tower L G _ y

variable (P : GaloisPinningData F E G) [Algebra.IsAlgebraic E L] [LocallyOfFiniteType G.X.hom]

theorem kernel_cellMap (x : Additive (lieKernel (GE) E)) :
    kernelBaseChangeLinearEquiv F K G L
        (kernelBaseChangeLinearEquiv K L (GK) L ((cellMap K L P).lie x)) =
      lieKernelMapLinear G ((Algebra.ofId E L).restrictScalars F)
        (kernelBaseChangeLinearEquiv F E G E x) := by
  rw [cellMap_lie, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    kernel_groupIso, base_kernel, kernelBaseChangeLinearEquiv_naturality]

/-- A rational Lie vector gives the same geometric vector by either tower. -/
theorem cellMap_rational (y : RationalLie.Space G) :
    (cellMap K L P).lie
        ((kernelBaseChangeLinearEquiv F E G E).symm (GeometricLie.extend E G y).val) =
      (kernelBaseChangeLinearEquiv K L (GK) L).symm
        (GeometricLie.extend L (GK) (targetMapLinear (𝟙 (GK)) K
          ((kernelFieldExtension (K := K) G).toAdditive y))).val := by
  apply (kernelBaseChangeLinearEquiv K L (GK) L).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (kernelBaseChangeLinearEquiv F K G L).injective
  rw [kernel_cellMap, LinearEquiv.apply_symm_apply, extend_scalar]
  exact GeometricLie.extend_tower L G _ y

variable {D : BasedDatum} {S : Set D.I}

/-- The two comparison identities for a Lie map between pinned cells. -/
structure CellMatch {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (P : GaloisPinningData F E G) (Q : GaloisPinningData K L H)
    (A : LeviCoordinates P.toSplitPinning D S) (A' : LeviCoordinates Q.toSplitPinning D S)
    (i : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅ H)
    (m : PinnedOrbit.CellMap P.toSplitPinning Q.toSplitPinning) : Prop where
  cartan {X : ToralPoint D E} {X' : ToralPoint D L}
    (hX : ∀ χ, X' χ = algebraMap E L (X χ))
    (z : RegularCartan P.toSplitPinning) (z' : RegularCartan Q.toSplitPinning)
    (hz : z.x = A.coordinates X) (hz' : z'.x = A'.coordinates X') :
    m.lie z.vector = z'.vector
  rational (y : RationalLie.Space G) :
    m.lie ((kernelBaseChangeLinearEquiv F E G E).symm (GeometricLie.extend E G y).val) =
      (kernelBaseChangeLinearEquiv K L H L).symm
        (GeometricLie.extend L H (((targetMapLinear i.hom K).toAddMonoidHom.comp
          (kernelFieldExtension (K := K) G).toAdditive) y)).val

theorem matches_extend (A : LeviCoordinates P.toSplitPinning D S) :
    CellMatch K L P (extend K L P) A (coordinates K L P A) (Iso.refl _) (cellMap K L P) where
  cartan hX := cellMap_cartan K L P A hX
  rational := cellMap_rational K L P

private def HasMap {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (P : GaloisPinningData F E G) (Q : GaloisPinningData K L H)
    (A : LeviCoordinates P.toSplitPinning D S) (A' : LeviCoordinates Q.toSplitPinning D S)
    (i : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅ H)
    (e : P.base.support ≃ Q.base.support) : Prop :=
  ∃ m : PinnedOrbit.CellMap P.toSplitPinning Q.toSplitPinning,
    CellMatch K L P Q A A' i m ∧ ∀ a, m.roots a = e a

private theorem hasMap_extend (A : LeviCoordinates P.toSplitPinning D S) :
    HasMap K L P (extend K L P) A (coordinates K L P A) (Iso.refl _) (simple K L P) :=
  ⟨cellMap K L P, matches_extend K L P A, fun _ => rfl⟩

end ScalarPinning

namespace LocalLieFamily
open GroupScheme.GaloisPointComparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsAlgebraic F K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
  [Algebra F (SeparableClosure K)] [Algebra (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F K (SeparableClosure K)]
  [Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure K)]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} (U : LocalLieFamily C e)
  (hC : C.Integral)
  (hπ : ∀ τ : Gal(SeparableClosure K/K), ∃ σ : Gal(SeparableClosure F/F),
    (∀ x, τ (algebraMap (SeparableClosure F) (SeparableClosure K) x) =
      algebraMap (SeparableClosure F) (SeparableClosure K) (σ x)) ∧ π'.proj τ = π.proj σ)

local notation "E" => SeparableClosure F
local notation "L" => SeparableClosure K
local notation "Q" => LocalLevi.scalarExtension C hC hπ

private theorem scalarMatches :
    ScalarPinning.HasMap K L C.P (Q).P C.L (Q).L (C.scalarComparison hC hπ).levi
      (ScalarPinning.simple K L C.P) := by
  dsimp only [LocalLevi.scalarComparison, LocalLevi.scalarExtension]
  exact ScalarPinning.hasMap_extend K L C.P C.L

/-- For matching integral scales the extended pinned rational vector is
conjugate over the upper field to the chosen pinned representative there. -/
theorem scalar_pinned_conjugate (U' : LocalLieFamily (C.scalarExtension hC hπ) e)
    (hs : ∀ a, U.c a = U'.c (ScalarPinning.simple K L C.P a))
    (b : RegularParameter π ρ S) (b' : RegularParameter π' ρ S)
    {X : ToralPoint D E} {X' : ToralPoint D L}
    (hx : toralOrbit S X = b.val) (hx' : toralOrbit S X' = b'.val)
    (hX : ∀ χ, X' χ = algebraMap E L (X χ)) :
    ∃ n : rationalPoints (C.scalarExtension hC hπ).M,
      n • (C.scalarComparison hC hπ).leviLie (U.y b) = U'.y b' := by
  obtain ⟨m, hm, he⟩ := scalarMatches hC hπ
  refine (C.scalarComparison hC hπ).pinned_conjugate (C := C) (C' := Q)
    U U' m ?_ b b' hx hx' ?_ ?_
  · exact fun a => (hs a).trans (congrArg U'.c (he a).symm)
  · exact hm.cartan hX
  · exact hm.rational (U.y b)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
