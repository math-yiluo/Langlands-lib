import Langlands.Endoscopy.LocalDuality.FiniteTorus
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.ZExtension

/-! # Torsion coinvariants of the algebraic fundamental group -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Restrict the map on coinvariants to the torsion subgroups. -/
def torsionMap {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    {N : Type w} [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : IntertwiningMap ρ τ) :
    Multiplicative (TorsionCoinvariants ρ) →* Multiplicative (TorsionCoinvariants τ) :=
  ((Coinvariants.map ρ τ f).restrict (p := Submodule.torsion ℤ (Coinvariants ρ))
    (q := Submodule.torsion ℤ (Coinvariants τ)) (by
      intro x hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, ?_⟩
      change (n.val : ℤ) • x = 0 at hn
      change (n.val : ℤ) • Coinvariants.map ρ τ f x = 0
      rw [← map_smul, hn, map_zero])).toAddMonoidHom.toMultiplicative

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The target of the reductive class map, with multiplicative notation. -/
abbrev ReductiveClasses (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) :=
  Multiplicative (TorsionCoinvariants (fundamentalGroupGalois F G K hG))

variable [IsSepClosure F K]

/-- Covariant map on torsion coinvariants for any reductive group morphism. -/
def reductiveClassesMap (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) : ReductiveClasses F K G hG →* ReductiveClasses F K H hH :=
  torsionMap (ρ := fundamentalGroupGalois F G K hG) (τ := fundamentalGroupGalois F H K hH)
    { toLinearMap := fundamentalGroupMap F K G H hG hH f
      isIntertwining' := fun σ => LinearMap.ext <|
        (algebraicFundamentalGroupMap F K G H hG hH
          (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1 σ }

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- Use the whole torus as maximal torus, retaining the chosen derived cover. -/
def wholeTorusChoice : Choice F T.toGrp :=
  { chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting with
    torus := T
    inclusion := 𝟙 _
    isMaximal := by
      refine ⟨hT, IsClosedSubgroup.of_iso (Iso.refl _), ?_⟩
      intro U i f _ hi h
      have := hi.mono_overHom
      refine ⟨i, h, ?_⟩
      apply Grp.hom_ext
      apply (cancel_mono i.hom.hom).mp
      change ((i ≫ f) ≫ i).hom.hom = ((𝟙 _) ≫ i).hom.hom
      rw [Category.assoc, h, Category.comp_id, Category.id_comp] }

/-- Transport the full cocharacter lattice to the chosen fundamental group
by quotient and canonical comparison. -/
def torusToFundamental : IntertwiningMap (torusAction F K T)
    (fundamentalGroupGalois F T.toGrp K hT.isConnectedReductive_of_fieldSplitting) where
  toLinearMap := ((wholeTorusChoice F T hT).comparison K
    (chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting)).comp
      ((wholeTorusChoice F T hT).projection K)
  isIntertwining' σ := LinearMap.ext fun x =>
    ((algebraicFundamentalGroupComparison F K T.toGrp hT.isConnectedReductive_of_fieldSplitting).1
      (wholeTorusChoice F T hT) (chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting)).2.2.2.1
        σ ((wholeTorusChoice F T hT).projection K x)

/-- Comparison of the two targets of torus duality. -/
def torusToReductive : TorusClasses F K T →*
    ReductiveClasses F K T.toGrp hT.isConnectedReductive_of_fieldSplitting :=
  torsionMap (torusToFundamental F K T hT)

/-- The torus comparison is bijective. A morphism factoring through a
maximal torus gives the cocharacter map followed by the quotient and the
change to the chosen presentation. -/
def TorusFundamentalStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
    Function.Bijective (torusToFundamental F K T hT) ∧
    Function.Bijective (torusToReductive F K T hT) ∧
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (a : Choice F G) (f : T ⟶ a.torus)
      (ν : cocharacterLattice (TorusPointsTensorGalois.baseChanged F K T)),
      fundamentalGroupMap F K T.toGrp G hT.isConnectedReductive_of_fieldSplitting hG
        (CommGroupScheme.groupHom f ≫ a.inclusion) (torusToFundamental F K T hT ν) =
      a.comparison K (chosenChoice F G hG) (a.projection K
        (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f))

end Langlands.Endoscopy.LocalDuality
