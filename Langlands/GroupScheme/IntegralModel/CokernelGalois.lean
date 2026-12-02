import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.IntegralModel.PointReductionCokernel
import Langlands.GroupScheme.IntegralModel.DescendedCokernelEvaluation
import Langlands.GroupScheme.IntegralModel.ResidueCoefficientComparison
import Langlands.GroupScheme.IntegralModel.ResidueLieCoefficientComparison
import Langlands.GroupScheme.Rational.VectorPointLieGalois

/-! # Coefficient compatibility of integral quotients from a descended cokernel -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 1200

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison

private theorem pow_eq_one_on_quotient {G B : Type u} [Group G] [Group B]
    {H : Subgroup G} [H.Normal] (e : G ⧸ H ≃* B) (p : ℕ)
    (hp : ∀ g : G, g ^ p ∈ H) (z : B) : z ^ p = 1 := by
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← map_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff (x ^ p)).mpr (hp x), map_one]

private theorem equivOfCokernelComparisons_conjugate
    {P D B W : Type u} [Group P] [AddCommGroup D] [Group B] [AddCommGroup W]
    (eP : P ≃* B) (eL : D ≃+ W) (v : B ≃* Multiplicative W)
    (σP : B → B) (σL : W → W)
    (hv : ∀ z, v (σP z) = Multiplicative.ofAdd (σL (Multiplicative.toAdd (v z))))
    (x x' : P) (y y' : D) (hx : eP x' = σP (eP x)) (hy : eL y' = σL (eL y))
    (h : (eP.trans (v.trans eL.toMultiplicative.symm)) x = Multiplicative.ofAdd y) :
    (eP.trans (v.trans eL.toMultiplicative.symm)) x' = Multiplicative.ofAdd y' := by
  let ℓ := eL.toMultiplicative
  have he : v (eP x) = Multiplicative.ofAdd (eL y) :=
    (ℓ.apply_symm_apply (v (eP x))).symm.trans (congrArg ℓ h)
  apply ℓ.injective
  change ℓ (ℓ.symm (v (eP x'))) = Multiplicative.ofAdd (eL y')
  rw [MulEquiv.apply_symm_apply, hx, hv, he]
  exact congrArg Multiplicative.ofAdd hy.symm

private def compatiblePointLieQuotients {Γ G V P L : Type u} [Group P] [AddCommGroup L]
    (pointAction : Γ → G → G) (lieAction : Γ → V → V)
    (points : Set G) (vectors : Set V) (pointClass : points → P) (lieClass : vectors → L) : Prop :=
  ∃ e : P ≃* Multiplicative L,
    ∀ (σ : Γ) (g : points) (X : vectors),
      e (pointClass g) = Multiplicative.ofAdd (lieClass X) →
        ∃ (hg : pointAction σ g.val ∈ points) (hX : lieAction σ X.val ∈ vectors),
          e (pointClass ⟨_, hg⟩) = Multiplicative.ofAdd (lieClass ⟨_, hX⟩)

/-- An isomorphism of a point quotient and a Lie quotient which is
compatible with the given point and Lie actions on representatives. -/
def PointLieQuotientGalois {Γ G V A : Type u} [CommGroup G] [AddCommGroup V]
    [CommRing A] [Module A V] (pointAction : Γ → G → G) (lieAction : Γ → V → V)
    (I J : Subgroup G) (C D : Submodule A V) : Prop :=
  compatiblePointLieQuotients pointAction lieAction I C
    (QuotientGroup.mk : I → I ⧸ J.subgroupOf I)
    (Submodule.Quotient.mk : C → C ⧸ D.comap C.subtype)

private theorem compatiblePointLieQuotients_of_representatives
    {Γ G V P L I J B W : Type u} [Group P] [AddCommGroup L] [Group B] [AddCommGroup W]
    (pointAction : Γ → G → G) (lieAction : Γ → V → V)
    (points : Set G) (vectors : Set V) (pointClass : points → P) (lieClass : vectors → L)
    (p : I → points) (l : J → vectors) (hp : Function.Surjective p) (hl : Function.Surjective l)
    (σP : Γ → I → I) (σL : Γ → J → J)
    (σB : Γ → B → B) (σW : Γ → W → W)
    (hP : ∀ σ x, (p (σP σ x)).val = pointAction σ (p x).val)
    (hL : ∀ σ x, (l (σL σ x)).val = lieAction σ (l x).val)
    (eP : P ≃* B) (eL : L ≃+ W) (v : B ≃* Multiplicative W)
    (hv : ∀ σ z, v (σB σ z) = Multiplicative.ofAdd (σW σ (Multiplicative.toAdd (v z))))
    (hPB : ∀ σ x, eP (pointClass (p (σP σ x))) = σB σ (eP (pointClass (p x))))
    (hLW : ∀ σ x, eL (lieClass (l (σL σ x))) = σW σ (eL (lieClass (l x)))) :
    compatiblePointLieQuotients pointAction lieAction points vectors pointClass lieClass := by
  refine ⟨eP.trans (v.trans eL.toMultiplicative.symm), ?_⟩
  intro σ g X h
  obtain ⟨x, rfl⟩ := hp g
  obtain ⟨Y, rfl⟩ := hl X
  have hg : pointAction σ (p x).val ∈ points := hP σ x ▸ (p (σP σ x)).property
  have hX : lieAction σ (l Y).val ∈ vectors := hL σ Y ▸ (l (σL σ Y)).property
  refine ⟨hg, hX, ?_⟩
  have hg' : (⟨_, hg⟩ : points) = p (σP σ x) := Subtype.ext (hP σ x).symm
  have hX' : (⟨_, hX⟩ : vectors) = l (σL σ Y) := Subtype.ext (hL σ Y).symm
  rw [hg', hX']
  exact equivOfCokernelComparisons_conjugate eP eL v (σB σ) (σW σ) (hv σ)
    _ _ _ _ (hPB σ x) (hLW σ Y) h

private theorem pointLieQuotientGalois_of_representatives
    {Γ G V A I J B W : Type u} [CommGroup G] [AddCommGroup V] [CommRing A] [Module A V]
    [Group B] [AddCommGroup W]
    (pointAction : Γ → G → G) (lieAction : Γ → V → V)
    (P N : Subgroup G) (L M : Submodule A V)
    (p : I → P) (l : J → L) (hp : Function.Surjective p) (hl : Function.Surjective l)
    (σP : Γ → I → I) (σL : Γ → J → J)
    (σB : Γ → B → B) (σW : Γ → W → W)
    (hP : ∀ σ x, (p (σP σ x)).val = pointAction σ (p x).val)
    (hL : ∀ σ x, (l (σL σ x)).val = lieAction σ (l x).val)
    (eP : (P ⧸ N.subgroupOf P) ≃* B) (eL : (L ⧸ M.comap L.subtype) ≃+ W)
    (v : B ≃* Multiplicative W)
    (hv : ∀ σ z, v (σB σ z) = Multiplicative.ofAdd (σW σ (Multiplicative.toAdd (v z))))
    (hPB : ∀ σ x, eP (QuotientGroup.mk (p (σP σ x))) = σB σ (eP (QuotientGroup.mk (p x))))
    (hLW : ∀ σ x, eL (Submodule.Quotient.mk (l (σL σ x))) = σW σ (eL (Submodule.Quotient.mk (l x)))) :
    PointLieQuotientGalois pointAction lieAction P N L M :=
  compatiblePointLieQuotients_of_representatives pointAction lieAction (P : Set G) (L : Set V)
    (QuotientGroup.mk : P → P ⧸ N.subgroupOf P)
    (Submodule.Quotient.mk : L → L ⧸ M.comap L.subtype)
    p l hp hl σP σL σB σW hP hL eP eL v hv hPB hLW

/-- Transport of the compatibility along equalities of the smaller subgroup
and submodule. -/
theorem PointLieQuotientGalois.congr {Γ G V A : Type u} [CommGroup G] [AddCommGroup V]
    [CommRing A] [Module A V] {pointAction : Γ → G → G} {lieAction : Γ → V → V}
    {I I' J J' : Subgroup G} {C C' D D' : Submodule A V}
    (hI : I = I') (hJ : J = J') (hC : C = C') (hD : D = D')
    (h : PointLieQuotientGalois pointAction lieAction I J C D) :
    PointLieQuotientGalois pointAction lieAction I' J' C' D' := by
  subst hI hJ hC hD
  exact h

/-- The compatibility written out: an isomorphism of the point quotient with
the Lie quotient which sends the class of an acted point to the class of the
acted Lie vector whenever it matches the two original classes. -/
theorem PointLieQuotientGalois.exists_equiv {Γ G V A : Type u} [CommGroup G] [AddCommGroup V]
    [CommRing A] [Module A V] {pointAction : Γ → G → G} {lieAction : Γ → V → V}
    {I J : Subgroup G} {C D : Submodule A V}
    (h : PointLieQuotientGalois pointAction lieAction I J C D) :
    ∃ e : (I ⧸ J.subgroupOf I) ≃* Multiplicative (C ⧸ D.comap C.subtype),
      ∀ (σ : Γ) (g : I) (X : C),
        e (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
          ∃ (hg : pointAction σ g.val ∈ I) (hX : lieAction σ X.val ∈ C),
            e (QuotientGroup.mk ⟨_, hg⟩) =
              Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩) :=
  h

section GenericEvaluation

variable {R K : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {M N : IntegralModel R K G}
    {H Q : GroupScheme (Spec (@CommRingCat.of (IsLocalRing.ResidueField R) Field.toCommRing))}
    [IsAffineHom H.X.hom] [IsAffineHom Q.X.hom]
    (f : N.Hom M (𝟙 G)) (i : M.specialFibre ⟶ H) (q : H ⟶ Q)

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Q.X.hom] in
private theorem exists_pointQuotientEquiv_eval
    [((N.integralPoints).subgroupOf M.integralPoints).Normal]
    (hN : N.IsSmooth) (hM : M.IsSmooth) (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hq : Function.Surjective (rationalPoints.map (i ≫ q)))
    (hK : (rationalPoints.map (i ≫ q)).ker = (rationalPoints.map f.specialFibreMap).range) :
    ∃ eP : (M.integralPoints ⧸ N.integralPoints.subgroupOf M.integralPoints) ≃* rationalPoints Q,
      ∀ x : M.integralSections,
        eP (QuotientGroup.mk (MonoidHom.ofInjective M.integralPointMap_injective x)) =
          rationalPoints.map q (rationalPoints.map i (M.reduction x)) :=
  ⟨pointQuotientEquivSpecialFibreCokernel f (i ≫ q) hN hM hC hq hK, fun x =>
    (pointQuotientEquivSpecialFibreCokernel_mk f (i ≫ q) hN hM hC hq hK x).trans
      (Category.assoc (M.reduction x) i.hom.hom q.hom.hom).symm⟩

private theorem exists_lieQuotientEquiv_eval
    (hN : N.IsSmooth) (hM : M.IsSmooth)
    (h : IsLocalRing.maximalIdeal R • M.lieLattice ≤ N.lieLattice)
    (hs : Function.Surjective (GenericLie.map R (i ≫ q)))
    (he : LinearMap.ker (GenericLie.map R (i ≫ q)) =
      LinearMap.range (GenericLie.map R f.specialFibreMap)) :
    ∃ eL : (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype) ≃+
        Additive (lieKernel Q (IsLocalRing.ResidueField R)),
      ∀ Y : M.LieModule, eL (Submodule.Quotient.mk (M.lieLatticeEquiv Y)) =
        Lie.targetMapLinear q (IsLocalRing.ResidueField R)
          (Lie.targetMapLinear i (IsLocalRing.ResidueField R)
            (GenericLie.equiv R M.specialFibre (M.lieReduction Y))) :=
  ⟨(lieLatticeQuotientEquivCokernelLie f (i ≫ q) hN hM h hs he).toAddEquiv.trans
      (GenericLie.equiv R Q).toAddEquiv, fun Y =>
    (congrArg (GenericLie.equiv R Q)
      (lieLatticeQuotientEquivCokernelLie_mk f (i ≫ q) hN hM h hs he Y)).trans
      (genericLie_map_equiv_comp R i q (M.lieReduction Y))⟩

private theorem exists_lieQuotientEquiv_evalOf
    (hN : N.IsSmooth) (hM : M.IsSmooth)
    (h : IsLocalRing.maximalIdeal R • M.lieLattice ≤ N.lieLattice)
    (hs : Function.Surjective (GenericLie.map R (i ≫ q)))
    (he : LinearMap.ker (GenericLie.map R (i ≫ q)) =
      LinearMap.range (GenericLie.map R f.specialFibreMap))
    (r : M.LieModule → Additive (lieKernel H (IsLocalRing.ResidueField R)))
    (hr : ∀ Y, r Y = Lie.targetMapLinear i (IsLocalRing.ResidueField R)
      (GenericLie.equiv R M.specialFibre (M.lieReduction Y))) :
    ∃ eL : (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype) ≃+
        Additive (lieKernel Q (IsLocalRing.ResidueField R)),
      ∀ Y : M.LieModule, eL (Submodule.Quotient.mk (M.lieLatticeEquiv Y)) =
        Lie.targetMapLinear q (IsLocalRing.ResidueField R) (r Y) := by
  obtain ⟨eL, heL⟩ := exists_lieQuotientEquiv_eval f i q hN hM h hs he
  exact ⟨eL, fun Y => (heL Y).trans
    (congrArg (Lie.targetMapLinear q (IsLocalRing.ResidueField R)) (hr Y).symm)⟩

end GenericEvaluation

section Coefficients

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (A L : Type u) [CommRing A] [IsDomain A] [HenselianLocalRing A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    [IsLocalHom (algebraMap R A)]

local notation "k" => IsLocalRing.ResidueField R
local notation "κ" => IsLocalRing.ResidueField A
local notation "Gₗ" => baseChanged K L G

private local instance cokernelGaloisGenericAffine : IsAffineHom (baseChanged K L G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap K L))
  infer_instance

/-- The coefficient action on the generic Lie algebra with its integral scalar ring. -/
def modelGenericLieConjugate (σ : L ≃ₐ[K] L) (X : GenericLie A (Gₗ)) : GenericLie A (Gₗ) :=
  (GenericLie.equiv A (Gₗ)).symm
    (Lie.baseChangeGaloisEquiv K L G σ (GenericLie.equiv A (Gₗ) X))

variable (M N : IntegralModel R K G)
    (Q₀ : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))
    [IsAffineHom Q₀.X.hom] (q₀ : M.specialFibre ⟶ Q₀)

private local instance cokernelGaloisSpecialFibreAffine :
    IsAffineHom (baseChanged k κ M.specialFibre).X.hom := by
  change IsAffineHom (pullback.snd M.specialFibre.X.hom (baseMap k κ))
  infer_instance

private local instance cokernelGaloisQuotientAffine :
    IsAffineHom (baseChanged k κ Q₀).X.hom := by
  change IsAffineHom (pullback.snd Q₀.X.hom (baseMap k κ))
  infer_instance

omit [IsAffineHom G.X.hom] [IsAffineHom Q₀.X.hom] in
/-- Residue points of an extended integral section, pushed to the descended
quotient, transform by the residue coefficient action. -/
theorem residueQuotientPoint_coefficientConjugateSection (α : A ≃ₐ[R] A)
    (x : (M.baseChange A L).integralSections) :
    rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
        (M.residueBaseChangePoint A L (M.coefficientConjugateSection A L α x)) =
      rationalConjugate k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
          (M.residueBaseChangePoint A L x)) := by
  have h₁ := congrArg (rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀))
    (M.residueBaseChangePoint_coefficientConjugateSection A L α x)
  have h₂ := rationalConjugate_naturality k κ q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
    (M.residueBaseChangePoint A L x)
  exact h₁.trans h₂.symm

set_option maxHeartbeats 200000 in
private theorem targetMapLinear_residueBaseChangeLie_conjugate (α : A ≃ₐ[R] A) (Y : (M.baseChange A L).LieModule) :
    Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
        (M.residueBaseChangeLie A L (M.coefficientConjugateLie A L α Y)) =
      Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
        (Lie.baseChangeGaloisEquiv k κ M.specialFibre (IsLocalRing.ResidueField.mapAlgEquiv' α)
          (M.residueBaseChangeLie A L Y)) :=
  congrArg (Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ)
    (M.residueBaseChangeLie_coefficientConjugateLie A L α Y)

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] [IsDomain A] in
private theorem targetMapLinear_specialFibre_galois (β : κ ≃ₐ[k] κ) (X : Additive (lieKernel (baseChanged k κ M.specialFibre) κ)) :
    Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
        (Lie.baseChangeGaloisEquiv k κ M.specialFibre β X) =
      Lie.baseChangeGaloisEquiv k κ Q₀ β
        (Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ X) :=
  Lie.baseChangeGaloisEquiv_target k κ q₀ β X

set_option maxHeartbeats 200000 in
/-- Residue tangent vectors of an extended integral Lie vector, pushed to the
descended quotient, transform by the residue coefficient action. -/
theorem residueQuotientLie_coefficientConjugateLie (α : A ≃ₐ[R] A)
    (Y : (M.baseChange A L).LieModule) :
    Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
        (M.residueBaseChangeLie A L (M.coefficientConjugateLie A L α Y)) =
      Lie.baseChangeGaloisEquiv k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
          (M.residueBaseChangeLie A L Y)) :=
  (targetMapLinear_residueBaseChangeLie_conjugate A L M Q₀ q₀ α Y).trans
    (targetMapLinear_specialFibre_galois A M Q₀ q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
    (M.residueBaseChangeLie A L Y))

section Evaluation

omit [IsAffineHom G.X.hom] in
private theorem residueBaseChangeLie_left_comp (Y : (M.baseChange A L).LieModule) :
    (M.residueBaseChangeLie A L Y).toMul.val.left =
      (GenericLie.equiv A (M.baseChange A L).specialFibre
        ((M.baseChange A L).lieReduction Y)).toMul.val.left ≫
        (M.specialFibreBaseChangeIso A L).inv.hom.hom.left := rfl

omit [IsAffineHom G.X.hom] in
private theorem residueBaseChangeLie_left (Y : (M.baseChange A L).LieModule) :
    (M.residueBaseChangeLie A L Y).toMul.val.left =
      (Lie.targetMapLinear (M.specialFibreBaseChangeIso A L).inv κ
        (GenericLie.equiv A (M.baseChange A L).specialFibre
          ((M.baseChange A L).lieReduction Y))).toMul.val.left :=
  residueBaseChangeLie_left_comp A L M Y

omit [IsAffineHom G.X.hom] in
private theorem residueBaseChangeLie_val (Y : (M.baseChange A L).LieModule) :
    (M.residueBaseChangeLie A L Y).toMul.val =
      (Lie.targetMapLinear (M.specialFibreBaseChangeIso A L).inv κ
        (GenericLie.equiv A (M.baseChange A L).specialFibre
          ((M.baseChange A L).lieReduction Y))).toMul.val :=
  Over.OverMorphism.ext (residueBaseChangeLie_left A L M Y)

omit [IsAffineHom G.X.hom] in
private theorem residueBaseChangeLie_toMul (Y : (M.baseChange A L).LieModule) :
    (M.residueBaseChangeLie A L Y).toMul =
      (Lie.targetMapLinear (M.specialFibreBaseChangeIso A L).inv κ
        (GenericLie.equiv A (M.baseChange A L).specialFibre
          ((M.baseChange A L).lieReduction Y))).toMul :=
  Subtype.ext (residueBaseChangeLie_val A L M Y)

omit [IsAffineHom G.X.hom] in
/-- The reduction of an extended integral tangent is the pushed generic
reduction of the model with extended coefficients. -/
private theorem residueBaseChangeLie_eq (Y : (M.baseChange A L).LieModule) :
    M.residueBaseChangeLie A L Y =
      Lie.targetMapLinear (M.specialFibreBaseChangeIso A L).inv κ
        (GenericLie.equiv A (M.baseChange A L).specialFibre
          ((M.baseChange A L).lieReduction Y)) :=
  Additive.toMul.injective (residueBaseChangeLie_toMul A L M Y)

variable [IsCommMonObj (baseChanged K L G).X]
    (f : (N.baseChange A L).Hom (M.baseChange A L) (𝟙 (baseChanged K L G)))

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] [IsAffineHom Q₀.X.hom] in
private theorem exists_pointQuotientEquiv_reduction
    (hM : (M.baseChange A L).IsSmooth) (hN : (N.baseChange A L).IsSmooth)
    (hC : (M.baseChange A L).congruenceSubgroup ≤ (N.baseChange A L).integralPoints)
    (hqP : Function.Surjective (rationalPoints.map
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)))
    (hkP : (rationalPoints.map
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)).ker =
        (rationalPoints.map f.specialFibreMap).range) :
    ∃ eP : ((M.baseChange A L).integralPoints ⧸
      (N.baseChange A L).integralPoints.subgroupOf (M.baseChange A L).integralPoints) ≃*
      rationalPoints (baseChanged k κ Q₀),
      ∀ x : (M.baseChange A L).integralSections,
        eP (QuotientGroup.mk
            (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x)) =
          rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
            (rationalPoints.map (M.specialFibreBaseChangeIso A L).inv
              ((M.baseChange A L).reduction x)) :=
  exists_pointQuotientEquiv_eval f (M.specialFibreBaseChangeIso A L).inv
    ((GroupScheme.baseChange (baseMap k κ)).map q₀) hN hM hC hqP hkP

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] [IsAffineHom Q₀.X.hom] in
private theorem exists_pointQuotientEquiv_residue
    (hM : (M.baseChange A L).IsSmooth) (hN : (N.baseChange A L).IsSmooth)
    (hC : (M.baseChange A L).congruenceSubgroup ≤ (N.baseChange A L).integralPoints)
    (hqP : Function.Surjective (rationalPoints.map
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)))
    (hkP : (rationalPoints.map
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)).ker =
        (rationalPoints.map f.specialFibreMap).range) :
    ∃ eP : ((M.baseChange A L).integralPoints ⧸
      (N.baseChange A L).integralPoints.subgroupOf (M.baseChange A L).integralPoints) ≃*
      rationalPoints (baseChanged k κ Q₀),
      ∀ x : (M.baseChange A L).integralSections,
        eP (QuotientGroup.mk
            (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x)) =
          rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
            (M.residueBaseChangePoint A L x) :=
  exists_pointQuotientEquiv_reduction A L M N Q₀ q₀ f hM hN hC hqP hkP

set_option maxHeartbeats 200000 in
omit [IsCommMonObj (baseChanged K L G).X] in
private theorem exists_lieQuotientEquiv_residue
    (hM : (M.baseChange A L).IsSmooth) (hN : (N.baseChange A L).IsSmooth)
    (hL : IsLocalRing.maximalIdeal A • (M.baseChange A L).lieLattice ≤
      (N.baseChange A L).lieLattice)
    (hqL : Function.Surjective (GenericLie.map A
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)))
    (hkL : LinearMap.ker (GenericLie.map A
      ((M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀)) =
        LinearMap.range (GenericLie.map A f.specialFibreMap)) :
    ∃ eL : ((M.baseChange A L).lieLattice ⧸
      (N.baseChange A L).lieLattice.comap (M.baseChange A L).lieLattice.subtype) ≃+
      Additive (lieKernel (baseChanged k κ Q₀) κ),
      ∀ Y : (M.baseChange A L).LieModule,
        eL (Submodule.Quotient.mk ((M.baseChange A L).lieLatticeEquiv Y)) =
          Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
            (M.residueBaseChangeLie A L Y) :=
  exists_lieQuotientEquiv_evalOf
    f (M.specialFibreBaseChangeIso A L).inv
    ((GroupScheme.baseChange (baseMap k κ)).map q₀) hN hM hL hqL hkL
    (M.residueBaseChangeLie A L) (residueBaseChangeLie_eq A L M)

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] [IsAffineHom Q₀.X.hom] in
private theorem pointQuotientEquiv_conjugate
    (eP : ((M.baseChange A L).integralPoints ⧸
      (N.baseChange A L).integralPoints.subgroupOf (M.baseChange A L).integralPoints) ≃*
      rationalPoints (baseChanged k κ Q₀))
    (hPeval : ∀ x : (M.baseChange A L).integralSections,
      eP (QuotientGroup.mk
          (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x)) =
        rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
          (M.residueBaseChangePoint A L x))
    (α : A ≃ₐ[R] A) (x : (M.baseChange A L).integralSections) :
    eP (QuotientGroup.mk (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective
        (M.coefficientConjugateSection A L α x))) =
      rationalConjugate k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (eP (QuotientGroup.mk
          (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x))) :=
  (hPeval (M.coefficientConjugateSection A L α x)).trans
    ((residueQuotientPoint_coefficientConjugateSection A L M Q₀ q₀ α x).trans
      (congrArg (rationalConjugate k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α))
        (hPeval x).symm))

set_option maxHeartbeats 200000 in
omit [IsCommMonObj (baseChanged K L G).X] in
private theorem lieQuotientEquiv_conjugate
    (eL : ((M.baseChange A L).lieLattice ⧸
      (N.baseChange A L).lieLattice.comap (M.baseChange A L).lieLattice.subtype) ≃+
      Additive (lieKernel (baseChanged k κ Q₀) κ))
    (hLeval : ∀ Y : (M.baseChange A L).LieModule,
      eL (Submodule.Quotient.mk ((M.baseChange A L).lieLatticeEquiv Y)) =
        Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
          (M.residueBaseChangeLie A L Y))
    (α : A ≃ₐ[R] A) (Y : (M.baseChange A L).LieModule) :
    eL (Submodule.Quotient.mk ((M.baseChange A L).lieLatticeEquiv
        (M.coefficientConjugateLie A L α Y))) =
      Lie.baseChangeGaloisEquiv k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (eL (Submodule.Quotient.mk ((M.baseChange A L).lieLatticeEquiv Y))) :=
  (hLeval (M.coefficientConjugateLie A L α Y)).trans
    ((residueQuotientLie_coefficientConjugateLie A L M Q₀ q₀ α Y).trans
      (congrArg (Lie.baseChangeGaloisEquiv k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' α))
        (hLeval Y).symm))

set_option maxHeartbeats 200000 in
omit [IsLocalRing R] [IsLocalHom (algebraMap R A)] [IsAffineHom G.X.hom] [HenselianLocalRing A]
    [IsCommMonObj (baseChanged K L G).X] in
private theorem integralPoint_coefficientConjugateSection
    (α : A ≃ₐ[R] A) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (x : (M.baseChange A L).integralSections) :
    (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective
        (M.coefficientConjugateSection A L α x)).val =
      rationalConjugate K L G σ
        (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x).val :=
  M.integralPointMap_coefficientConjugateSection A L α σ hσ x

set_option maxHeartbeats 200000 in
omit [IsLocalRing R] [HenselianLocalRing A] [IsLocalHom (algebraMap R A)]
    [IsCommMonObj (baseChanged K L G).X] in
private theorem lieLattice_coefficientConjugateLie
    (α : A ≃ₐ[R] A) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (Y : (M.baseChange A L).LieModule) :
    ((M.baseChange A L).lieLatticeEquiv (M.coefficientConjugateLie A L α Y)).val =
      modelGenericLieConjugate (G := G) A L σ ((M.baseChange A L).lieLatticeEquiv Y).val :=
  M.lieMap_coefficientConjugateLie A L α σ hσ Y

set_option maxHeartbeats 400000 in
private theorem pointLieQuotientGalois_of_evaluations
    [PerfectField (IsLocalRing.ResidueField R)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [Fact (ringChar (IsLocalRing.ResidueField R)).Prime]
    [Smooth Q₀.X.hom] [IsCommMonObj Q₀.X] [ConnectedSpace Q₀.X.left]
    (eP : ((M.baseChange A L).integralPoints ⧸
      (N.baseChange A L).integralPoints.subgroupOf (M.baseChange A L).integralPoints) ≃*
      rationalPoints (baseChanged k κ Q₀))
    (eL : ((M.baseChange A L).lieLattice ⧸
      (N.baseChange A L).lieLattice.comap (M.baseChange A L).lieLattice.subtype) ≃+
      Additive (lieKernel (baseChanged k κ Q₀) κ))
    (hPeval : ∀ x : (M.baseChange A L).integralSections,
      eP (QuotientGroup.mk
          (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective x)) =
        rationalPoints.map ((GroupScheme.baseChange (baseMap k κ)).map q₀)
          (M.residueBaseChangePoint A L x))
    (hLeval : ∀ Y : (M.baseChange A L).LieModule,
      eL (Submodule.Quotient.mk ((M.baseChange A L).lieLatticeEquiv Y)) =
        Lie.targetMapLinear ((GroupScheme.baseChange (baseMap k κ)).map q₀) κ
          (M.residueBaseChangeLie A L Y))
    (hExp : ∀ g : (M.baseChange A L).integralPoints,
      g.val ^ ringChar k ∈ (N.baseChange A L).integralPoints)
    (α : (L ≃ₐ[K] L) → (A ≃ₐ[R] A))
    (hα : ∀ σ, (algebraMap A L).comp (α σ).toRingHom = σ.toRingHom.comp (algebraMap A L)) :
    PointLieQuotientGalois (fun σ g => rationalConjugate K L G σ g)
      (modelGenericLieConjugate (G := G) A L)
      (M.baseChange A L).integralPoints (N.baseChange A L).integralPoints
      (M.baseChange A L).lieLattice (N.baseChange A L).lieLattice := by
  have hPow (z : rationalPoints (baseChanged k κ Q₀)) : z ^ ringChar k = 1 :=
    pow_eq_one_on_quotient eP (ringChar k) hExp z
  obtain ⟨v, hv⟩ := RelativeRoot.exists_galoisEquivariantPointLieEquiv_of_residuePower
    k κ Q₀ (ringChar k) hPow
  exact pointLieQuotientGalois_of_representatives
    (I := (M.baseChange A L).integralSections) (J := (M.baseChange A L).LieModule)
    (B := rationalPoints (baseChanged k κ Q₀))
    (W := Additive (lieKernel (baseChanged k κ Q₀) κ))
    (fun σ g => rationalConjugate K L G σ g) (modelGenericLieConjugate (G := G) A L)
    (M.baseChange A L).integralPoints (N.baseChange A L).integralPoints
    (M.baseChange A L).lieLattice (N.baseChange A L).lieLattice
    (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective)
    (M.baseChange A L).lieLatticeEquiv
    (MonoidHom.ofInjective (M.baseChange A L).integralPointMap_injective).surjective
    (M.baseChange A L).lieLatticeEquiv.surjective
    (fun σ => M.coefficientConjugateSection A L (α σ))
    (fun σ => M.coefficientConjugateLie A L (α σ))
    (fun σ z => rationalConjugate k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' (α σ)) z)
    (fun σ Y => Lie.baseChangeGaloisEquiv k κ Q₀ (IsLocalRing.ResidueField.mapAlgEquiv' (α σ)) Y)
    (fun σ x => integralPoint_coefficientConjugateSection A L M (α σ) σ (hα σ) x)
    (fun σ Y => lieLattice_coefficientConjugateLie A L M (α σ) σ (hα σ) Y)
    eP eL v
    (fun σ z => hv (IsLocalRing.ResidueField.mapAlgEquiv' (α σ)) z)
    (fun σ x => pointQuotientEquiv_conjugate A L M N Q₀ q₀ eP hPeval (α σ) x)
    (fun σ Y => lieQuotientEquiv_conjugate A L M N Q₀ q₀ eL hLeval (α σ) Y)

set_option maxHeartbeats 400000 in
/-- A descended affine cokernel and the residue-characteristic power inclusion
give a coefficient-equivariant comparison of the integral model quotients. -/
def DescendedCokernelPointLieGaloisStatement
    [PerfectField (IsLocalRing.ResidueField R)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [Fact (ringChar (IsLocalRing.ResidueField R)).Prime]
    [Smooth Q₀.X.hom] [IsCommMonObj Q₀.X] [ConnectedSpace Q₀.X.left] : Prop :=
  (M.baseChange A L).IsSmooth → (N.baseChange A L).IsSmooth →
  (M.baseChange A L).congruenceSubgroup ≤ (N.baseChange A L).integralPoints →
  IsLocalRing.maximalIdeal A • (M.baseChange A L).lieLattice ≤ (N.baseChange A L).lieLattice →
  (∀ g : (M.baseChange A L).integralPoints,
      g.val ^ ringChar k ∈ (N.baseChange A L).integralPoints) →
  ∀ (α : (L ≃ₐ[K] L) → (A ≃ₐ[R] A)),
    (∀ σ, (algebraMap A L).comp (α σ).toRingHom = σ.toRingHom.comp (algebraMap A L)) →
    let q' := (M.specialFibreBaseChangeIso A L).inv ≫ (GroupScheme.baseChange (baseMap k κ)).map q₀
    Function.Surjective (rationalPoints.map q') →
    (rationalPoints.map q').ker = (rationalPoints.map f.specialFibreMap).range →
    Function.Surjective (GenericLie.map A q') →
    LinearMap.ker (GenericLie.map A q') = LinearMap.range (GenericLie.map A f.specialFibreMap) →
    PointLieQuotientGalois (fun σ g => rationalConjugate K L G σ g)
      (modelGenericLieConjugate (G := G) A L)
      (M.baseChange A L).integralPoints (N.baseChange A L).integralPoints
      (M.baseChange A L).lieLattice (N.baseChange A L).lieLattice

set_option maxHeartbeats 400000 in
/-- Compare the two integral quotients through the points and the Lie algebra
of the same descended cokernel. -/
theorem pointLieQuotientGalois_of_descendedCokernel
    [PerfectField (IsLocalRing.ResidueField R)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [Fact (ringChar (IsLocalRing.ResidueField R)).Prime]
    [Smooth Q₀.X.hom] [IsCommMonObj Q₀.X] [ConnectedSpace Q₀.X.left] :
    DescendedCokernelPointLieGaloisStatement A L M N Q₀ q₀ f := by
  intro hM hN hC hL hExp α hα q' hqP hkP hqL hkL
  obtain ⟨eP, hP⟩ := exists_pointQuotientEquiv_residue A L M N Q₀ q₀ f hM hN hC hqP hkP
  obtain ⟨eL, hL'⟩ := exists_lieQuotientEquiv_residue A L M N Q₀ q₀ f hM hN hL hqL hkL
  exact pointLieQuotientGalois_of_evaluations A L M N Q₀ q₀ eP eL hP hL' hExp α hα

end Evaluation

end Coefficients

end Langlands.GroupScheme.IntegralModel
