import Langlands.Endoscopy.Weighted.ToralTerms
import Langlands.Endoscopy.Weighted.ToralTransport
import Langlands.Endoscopy.Weighted.ScalarGalois

/-! # Integral loci under a change of model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open GroupScheme.GaloisPointComparison Nonstandard Langlands.Ngo.Nonstandard
open PrimeDescent
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000

namespace LeviExtension
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]
    [IsAffineHom M.X.hom] [IsAffineHom M'.X.hom] (E : LeviExtension i j)

private local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

theorem stage_inclusion (y : Additive (lieKernel M K)) :
    stageLie E.ambient (Lie.targetMapLinear i K y) =
      Lie.targetMapLinear j K (stageLie E.levi y) := by
  let z := (Lie.kernelBaseChangeLinearEquiv F K M K).symm y
  have h : (Lie.kernelBaseChangeLinearEquiv F K G K).symm (Lie.targetMapLinear i K y) =
      Lie.targetMapLinear ((GroupScheme.baseChange (baseMap F K)).map i) K z := by
    apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    exact (congrArg Additive.ofMul (Lie.kernelBaseChangeEquiv_target (K := K) i z.toMul)).trans
      (congrArg (Lie.targetMapLinear i K) ((Lie.kernelBaseChangeLinearEquiv F K M K).apply_symm_apply y))
  change Lie.targetMapLinear E.ambient.hom K
      ((Lie.kernelBaseChangeLinearEquiv F K G K).symm (Lie.targetMapLinear i K y)) =
    Lie.targetMapLinear j K (Lie.targetMapLinear E.levi.hom K z)
  rw [h, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, E.square,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

variable [ValuativeRel F] [ValuativeRel K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
    {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[K] K G'}
    (d : (B.baseChange ↥𝒪[K] K).Iso B' E.ambient)

include d in
omit [IsAffineHom M.X.hom] [IsAffineHom M'.X.hom] in
private theorem stage_lattice (g : rationalPoints (baseChanged F K G))
    (y : RationalLie.Space (baseChanged F K G)) :
    rationalPoints.map E.ambient.hom g • Lie.targetMapLinear E.ambient.hom K y ∈
      RationalLie.lattice B' ↔ g • y ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) := by
  have he : rationalPoints.map E.ambient.hom g • Lie.targetMapLinear E.ambient.hom K y =
      Lie.targetMapLinear E.ambient.hom K (g • y) := by
    change adjoint G' K (AffineWeil.sectionsCoeffEquiv K G' (rationalPoints.map E.ambient.hom g)) _ = _
    rw [AffineWeil.sectionsCoeffEquiv_target]
    exact (SplitExistence.targetMapLinear_adjoint _ _ _ _).symm
  rw [he]
  constructor
  · intro hx
    rw [← Lie.targetMapLinear_hom_inv E.ambient K (g • y)]
    exact d.symm.toHom.map_lieLattice_le
      ⟨(GenericLie.equiv ↥𝒪[K] G').symm (Lie.targetMapLinear E.ambient.hom K (g • y)), hx, rfl⟩
  · intro hx
    exact d.toHom.map_lieLattice_le
      ⟨(GenericLie.equiv ↥𝒪[K] (baseChanged F K G)).symm (g • y), hx, rfl⟩

end LeviExtension

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}

/-- A pair in common toral coordinates whose ambient integral loci agree. -/
def IntegralPair (C : LocalLevi π ρ S) (X Y : ToralPoint D (SeparableClosure F))
    (x y : RationalLie.Space C.M) : Prop :=
  C.JointDiagonalization X Y x y ∧ ∀ g : rationalPoints C.G,
    g • Lie.targetMapLinear C.i F x ∈ RationalLie.lattice C.B ↔
      g • Lie.targetMapLinear C.i F y ∈ RationalLie.lattice C.B

theorem IntegralPair.smul {X Y : ToralPoint D (SeparableClosure F)} {x y : RationalLie.Space C.M}
    (h : C.IntegralPair X Y x y) (n : rationalPoints C.M) : C.IntegralPair X Y (n • x) (n • y) := by
  refine ⟨h.1.smul n, fun g => ?_⟩
  rw [target_smul, target_smul, ← mul_smul, ← mul_smul]
  exact h.2 _

variable {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    [Algebra ↥𝒪[F] ↥𝒪[P.K]] [Algebra ↥𝒪[F] P.K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[P.K] P.K] [IsScalarTower ↥𝒪[F] F P.K]
    {C' : LocalLevi π' ρ S} {H : LeviExtension C.i C'.i}

theorem IntegralPair.of_stage {X : ToralPoint D (SeparableClosure F)}
    {X' Y : ToralPoint D (SeparableClosure P.K)}
    {x : RationalLie.Space C.M} {m : Points (SeparableClosure F) C.M}
    {y : Additive (lieKernel C.M P.K)}
    (hm : C.Diagonalizes x X m) (hy : C.RealizesDiagonal P m Y y)
    (hl : P.SameIntegralLocus C.B (Lie.targetMapLinear C.i F x) (Lie.targetMapLinear C.i P.K y))
    (A : TorusAlignment C C' H)
    (hj : A.sep = Spec.map (CommRingCat.ofHom P.closureEquiv.toRingEquiv.toRingHom))
    (d : (C.B.baseChange ↥𝒪[P.K] P.K).Iso C'.B H.ambient)
    (he : ∀ χ, P.closureEquiv (X χ) = X' χ) (hr : ToralRegular X') (hs : ToralRegular Y) :
    C'.IntegralPair X' Y (scalarLie H.levi x) (stageLie H.levi y) := by
  refine ⟨⟨hr, hs, _, A.diagonalizes_base P.closureEquiv hj hm he, hy.diagonalizes A hj⟩, ?_⟩
  intro g
  let t := rationalPoints.map H.ambient.inv g
  have ht : rationalPoints.map H.ambient.hom t = g := by
    simp only [t, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  rw [← ht, ← H.stage_inclusion]
  change rationalPoints.map H.ambient.hom t • Lie.targetMapLinear C'.i P.K (H.leviLie x) ∈ _ ↔
    rationalPoints.map H.ambient.hom t • Lie.targetMapLinear H.ambient.hom P.K
      ((Lie.kernelBaseChangeLinearEquiv F P.K C.G P.K).symm (Lie.targetMapLinear C.i P.K y)) ∈ _
  rw [← H.lie_inclusion]
  exact (H.stage_lattice d t (RationalLie.extend P.K (Lie.targetMapLinear C.i F x))).trans
    ((hl t).trans (H.stage_lattice d t _).symm)

end LocalLevi

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e} {b b' : RegularParameter π ρ S}
    {X Y : ToralPoint D (SeparableClosure F)} {c : LeviClasses (U.y b)} {d : LeviClasses (U.y b')}

theorem ClassMatch.integralMatch (h : U.ClassMatch b b' X Y c d)
    {x y : RationalLie.Space C.M} (hp : C.IntegralPair X Y x y)
    {n : rationalPoints C.M} (hn : U.leviPoint b c = n • x) : U.IntegralMatch b b' X Y c d := by
  obtain ⟨z, hz, hrep⟩ := h
  refine ⟨z, hz, hrep, ?_⟩
  rw [hn] at hz ⊢
  rw [hz.unique (hp.smul n).1]
  exact (hp.smul n).2

end LocalLieFamily
end Langlands.Endoscopy.Weighted
