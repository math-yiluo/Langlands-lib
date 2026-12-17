import Langlands.Ngo.Local.WeilConstancy
import Langlands.GroupScheme.Loop.KernelDimension
import Langlands.GroupScheme.Loop.ValuationLattice
import Langlands.GroupScheme.Loop.PicardExtension
import Langlands.GroupScheme.IntegralModel.NormalizedWeilProof
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof

/-! # The local Picard quotient for normalization of a fixed Weil group -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.GroupScheme.Loop

open IndSchemePresentation FppfTorsor

variable {K : Type u} [Field K] [IsAlgClosed K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  [IsCommMonObj J.X] [IsCommMonObj H.X]

/-- The geometric surjection and the affine kernel, with the dimension comparison
for any presentations of the two framed torsor functors. -/
def PicardQuotient (f : J ⟶ H) : Prop :=
  let p := Functor.whiskerRight
    (picardExtension (k := CommRingCat.of K) twistedTorsorStatement f) (forget CommGrpCat)
  IsLoopMap f p ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
      Function.Surjective (p.app (CommAlgCat.of K L))) ∧
    ∃ Q : GroupScheme (Spec (CommRingCat.of K)),
      IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
      Nonempty (KernelPresentation (picardLaw (k := CommRingCat.of K) J) p Q) ∧
      topologicalKrullDim Q.X.left = (↑(lieColength f) : WithBot ℕ∞) ∧
      ∀ (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J))
        (U : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H)),
        @Continuous _ _ P.geometricTopology U.geometricTopology (p.app (CommAlgCat.of K K)) ∧
        P.dim = topologicalKrullDim Q.X.left

theorem picardQuotient_of_constant (hk : PicardKernelStatement.{u}) (f : J ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (hc : ∀ _ : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H),
      ConstantOnDomains (grassmannian (k := CommRingCat.of K) H)) :
    PicardQuotient (K := K) f := by
  let p := mapGroupOfTwists (k := CommRingCat.of K) twistedTorsorStatement f
  have hp : IsLoopMap f p := isLoopMap_mapGroupOfTwists f
  obtain ⟨Q, hQ, hA, hF, ⟨D⟩, hdim⟩ :=
    hk K J H f hf (picardLaw (k := CommRingCat.of K) J) p hp
  refine ⟨hp, fun L _ _ _ => hp.surjective hf fieldCosetComparison L,
    Q, hQ, hA, hF, ⟨D⟩, hdim, ?_⟩
  intro P U
  exact ⟨(geometricContinuity P).1 U p,
    D.dim_eq (picardLaw (k := CommRingCat.of K) H) hp hf fieldCosetComparison P U (hc U)⟩

omit [IsAlgClosed K] in
theorem PicardQuotient.dim_eq {f : J ⟶ H} (h : PicardQuotient (K := K) f)
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J))
    (U : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H)) :
    P.dim = (↑(lieColength f) : WithBot ℕ∞) := by
  obtain ⟨_, _, _, _, _, _, _, he, hd⟩ := h
  exact (hd P U).2.trans he

variable {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
  (M : IntegralModel (PowerSeries K) (LaurentSeries K) T)
  [Smooth M.group.X.hom] [IsCommMonObj M.group.X]

/-- The valuation of a rational point is the coordinate of its framed class in
a discrete lattice, for every presentation by finite type stages. -/
def ValuationTopology {n : ℕ} (v : rationalPoints T →* (Fin n → Multiplicative ℤ)) : Prop :=
  ∀ P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian M.group), P.FiniteType →
    let L := picardLaw (k := CommRingCat.of K) M.group
    letI := L.group (CommAlgCat.of K K)
    letI : TopologicalSpace (Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K)) :=
      P.geometricTopology
    P.dim = 0 ∧
      ∃ e : Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K) ≃ₜ*
          (Fin n → Multiplicative ℤ),
        ∀ x : rationalPoints T, e (loopClassHom L (CommAlgCat.of K K) (rationalLoopEquiv M x)) = v x

theorem valuationTopology_of_descent
    {B X : Type u} [CommRing B] [Algebra (PowerSeries K) B] [Module.Flat (PowerSeries K) B]
    [AddCommGroup X] {W : Type v} [Group W]
    {ρ : W →* (B →ₐ[PowerSeries K] B)} {τ : W →* (X ≃ₗ[ℤ] X)}
    (h : LaurentUnitsDescend K B) (d : M.group.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ)
    {n : ℕ} (v : rationalPoints T →* (Fin n → Multiplicative ℤ))
    (hs : Function.Surjective v) (hv : v.ker = M.integralPoints) :
    ValuationTopology M v := by
  intro P hp
  obtain ⟨hd, hz⟩ := h.discrete d P hp
  let L := picardLaw (k := CommRingCat.of K) M.group
  exact ⟨hz, valuationHomeomorph M L v hs hv P hd, valuationEquiv_rational M L v hs hv⟩

end Langlands.GroupScheme.Loop

namespace Langlands.GroupScheme.IntegralModel

open CommutativeAlgebra.NormalizedCover Loop

/-- A normalized fixed Weil model with the Picard comparison, including the
valuation of the class of every rational point of the generic group. -/
def HasNormalizedPicard {K : Type u} [Field K]
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K)
      (LaurentSeries K)) j)) : Prop :=
  let T := (GroupScheme.baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G.toGrp
  haveI : IsAffine T.X.left := by
    change IsAffine (Limits.pullback G.toGrp.X.hom
      (Spec.algebraMap (PowerSeries K) (LaurentSeries K)))
    infer_instance
  haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  ∃ (hg : Function.Bijective (generic (PowerSeries K) (LaurentSeries K) C))
    (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (_ : IsAffine H.toGrp.X.left) (_ : Smooth H.toGrp.X.hom)
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ),
    let M := normalizedModel (LaurentSeries K) ρ τ j d hg hj
    let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    haveI : Smooth M.group.X.hom := (inferInstance : Smooth H.toGrp.X.hom)
    haveI : IsCommMonObj M.group.X := (inferInstance : IsCommMonObj H.toGrp.X)
    M.IsFiniteTypeNeron ∧ M.HasGreatestBoundedPoints ∧ Function.Injective M.integralPointMap ∧
      (GroupScheme.baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f ≫
        M.genericIso.hom = 𝟙 T ∧
      PicardQuotient (K := K) f ∧
      ∃ (n : ℕ) (v : rationalPoints T →* (Fin n → Multiplicative ℤ)),
        Function.Surjective v ∧ v.ker = M.integralPoints ∧ ValuationTopology M v

theorem hasNormalizedPicard (hb : Ngo.LinearSpringer.BranchExtensionStatement.{u})
    (hk : PicardKernelStatement.{u}) {K : Type u} [Field K] [IsAlgClosed K]
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    [Module.Free (PowerSeries K) C]
    [Algebra.Etale (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C)]
    {X : Type u} [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    {W : Type v} [Group W] [Finite W] (hW : IsUnit (Nat.card W : K))
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K)
      (LaurentSeries K)) j)) :
    HasNormalizedPicard ρ τ G j hj := by
  obtain ⟨hg, H, hA, hS, d, hN, hB, hi, n, v, hs, hv⟩ :=
    normalizedNeron K C X W hW ρ τ G j hj
  obtain ⟨_, _, _, _, hfin, hfree, _⟩ := normalization (PowerSeries K) (LaurentSeries K) C
  have : Module.Flat (PowerSeries K) (algebra (PowerSeries K) (LaurentSeries K) C) :=
    Module.Flat.of_free
  have h := LaurentUnitsDescend.of_normalization hb K C
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  let M := normalizedModel (LaurentSeries K) ρ τ j d hg hj
  have : Smooth M.group.X.hom := hS
  have : IsCommMonObj M.group.X := (inferInstance : IsCommMonObj H.toGrp.X)
  refine ⟨hg, H, hA, hS, d, hN, hB, hi, normalizedModel_compatible _ ρ τ j d hg hj,
    ?_, n, v, hs, hv, valuationTopology_of_descent M h d v hs hv⟩
  exact picardQuotient_of_constant hk _
    (AffinePointComparison.isIso_baseChange_map (LaurentSeries K) _
      (isIso_normalizedComparison (LaurentSeries K) ρ τ j d hg hj))
    (h.constantOnDomains d)

end Langlands.GroupScheme.IntegralModel
