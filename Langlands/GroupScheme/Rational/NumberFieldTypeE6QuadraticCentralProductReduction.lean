import Langlands.GroupScheme.Rational.TypeA2PowerWeilProduct
import Langlands.GroupScheme.AffineHomImageProof
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.Reductive.CommutingMultiplicationFiniteCenters
import Langlands.GroupScheme.Reductive.CommutingMultiplicationKernel
import Langlands.GroupScheme.Reductive.SimpleFactorPresentation
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleProduct
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.LinearAlgebra.CartanE6ComplementaryTypeA2

/-! # Reduction of the type `E₆` central product statement -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.CartanE6Root
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

/-- Over a field `F` of characteristic zero, let `G` be simply connected with a Tits index of
`G_K` numbered by `CartanMatrix.E 6`, where `K/F` is finite Galois. Let `c₁ : C₁ ⟶ G` be a
closed connected reductive subgroup whose base change to `K` is the centralizer of a
cocharacter `ν` of the maximal split torus pairing positively with the simple roots `1` and `3`
(Bourbaki's `α₂` and `α₄`) and trivially with the others; let `ν₁`, `ν₃` be cocharacters
pairing positively with only `1`, respectively only `3`. Then there are closed simply connected
subgroups `H` and `A` of `G` whose points commute, such that every closed subgroup containing
`H` and `A` contains `C₁`, and whose Dynkin diagrams are disjoint unions of copies of `A₂`. -/
def TypeE6StandardLeviComplementStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [IsGalois F K] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsSimplyConnected G →
    ∀ (d : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
      (e : d.Vertex ≃ Fin 6), (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) →
    ∀ (C₁ : GroupScheme (Spec (CommRingCat.of F))) (c₁ : C₁ ⟶ G),
      IsClosedSubgroup c₁ → IsConnectedReductive C₁ →
    ∀ (ν ν₁ ν₃ : cocharacterLattice d.splitTorus) (m m₁ m₃ : ℤ), 0 < m → 0 < m₁ → 0 < m₃ →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν =
        if e a ∈ shortArmAndCenter then m else 0) →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν₁ =
        if e a = 1 then m₁ else 0) →
      (∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν₃ =
        if e a = 3 then m₃ else 0) →
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.splitInclusion)).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c₁) →
      ∃ (H A : GroupScheme (Spec (CommRingCat.of F))) (h : H ⟶ G) (b : A ⟶ G)
        (hh : IsClosedSubgroup h) (hb : IsClosedSubgroup b),
        IsSimplyConnected H ∧ IsSimplyConnected A ∧
        (∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ H.X) (y : T ⟶ A.X),
          Commute (x ≫ h.hom.hom) (y ≫ b.hom.hom)) ∧
        (∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsClosedSubgroup i →
          (∃ h' : H ⟶ D, h' ≫ i = h) → (∃ b' : A ⟶ D, b' ≫ i = b) →
            ∃ c' : C₁ ⟶ D, c' ≫ i = c₁) ∧
        (haveI := hh.isAffineHom
         haveI := hh.locallyOfFiniteType
         ∃ (dH : TitsIndexData H) (J : Type u), dH.IsTypeA2Power J) ∧
        (haveI := hb.isAffineHom
         haveI := hb.locallyOfFiniteType
         ∃ (dA : TitsIndexData A) (J : Type u), dA.IsTypeA2Power J)

/-- Under the hypotheses of `NumberFieldTypeE6QuadraticLeviCentralProductStatement`, the
subgroup `t : C ⟶ G` factors through a closed connected reductive subgroup `c₁ : C₁ ⟶ G` over
`F` whose base change to `E` is the centralizer of a cocharacter `ν` of the maximal split torus
of `G_E` pairing positively with the simple roots `1` and `3` (Bourbaki's `α₂` and `α₄`) of an
`E₆` numbering and trivially with the others, and there are cocharacters `ν₁`, `ν₃` of that
torus pairing positively with only `1`, respectively only `3`. -/
def NumberFieldTypeE6QuadraticLeviEnlargementStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 6),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b)) →
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E],
      (∀ [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom]
        [LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom]
        (d' : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F E)).obj G))
        (e' : d'.Vertex ≃ Fin 6),
        (∀ a b, d'.cartan a b = CartanMatrix.E 6 (e' a) (e' b)) →
        e'.symm 1 ∈ d'.distinguishedVertices ∧ e'.symm 3 ∈ d'.distinguishedVertices) →
      ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (t : C ⟶ G),
        IsQuadraticOppositeMinimalParabolicLevi E t →
        ∃ (C₁ : GroupScheme (Spec (CommRingCat.of F))) (c₁ : C₁ ⟶ G) (f : C ⟶ C₁),
          IsClosedSubgroup c₁ ∧ IsConnectedReductive C₁ ∧ f ≫ c₁ = t ∧
          ∃ (d' : TitsIndexData ((GroupScheme.baseChange (algebraBaseMap F E)).obj G))
            (e' : d'.Vertex ≃ Fin 6) (ν ν₁ ν₃ : cocharacterLattice d'.splitTorus)
            (m m₁ m₃ : ℤ),
            (∀ a c, d'.cartan a c = CartanMatrix.E 6 (e' a) (e' c)) ∧
            0 < m ∧ 0 < m₁ ∧ 0 < m₃ ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν =
              if e' a ∈ shortArmAndCenter then m else 0) ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν₁ =
              if e' a = 1 then m₁ else 0) ∧
            (∀ a : d'.Vertex, latticePairing d'.splitTorus (d'.rootRestriction a.val) ν₃ =
              if e' a = 3 then m₃ else 0) ∧
            (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d'.splitInclusion)).IsRepresentedBy
              ((GroupScheme.baseChange (algebraBaseMap F E)).map c₁)

namespace TypeA2WeilProduct

variable {F : Type u} [Field F] {X Y : GroupScheme (Spec (CommRingCat.of F))}

/-- Decompositions of `X` and `Y` give a decomposition of `X × Y`, indexed by the disjoint
union of the two index sets. -/
def tensor (Δ₁ : TypeA2WeilProduct X) (Δ₂ : TypeA2WeilProduct Y) :
    TypeA2WeilProduct (X ⊗ Y) where
  Index := Δ₁.Index ⊕ Δ₂.Index
  field := Sum.elim Δ₁.field Δ₂.field
  isField := fun
    | .inl i => Δ₁.isField i
    | .inr i => Δ₂.isField i
  algebra := fun
    | .inl i => Δ₁.algebra i
    | .inr i => Δ₂.algebra i
  finiteDimensional := fun
    | .inl i => Δ₁.finiteDimensional i
    | .inr i => Δ₂.finiteDimensional i
  factor := fun
    | .inl i => Δ₁.factor i
    | .inr i => Δ₂.factor i
  isAffineHom := fun
    | .inl i => Δ₁.isAffineHom i
    | .inr i => Δ₂.isAffineHom i
  isAffine := fun
    | .inl i => Δ₁.isAffine i
    | .inr i => Δ₂.isAffine i
  locallyFiniteType := fun
    | .inl i => Δ₁.locallyFiniteType i
    | .inr i => Δ₂.locallyFiniteType i
  simplyConnected := fun
    | .inl i => Δ₁.simplyConnected i
    | .inr i => Δ₂.simplyConnected i
  absolutelyAlmostSimple := fun
    | .inl i => Δ₁.absolutelyAlmostSimple i
    | .inr i => Δ₂.absolutelyAlmostSimple i
  index := fun
    | .inl i => Δ₁.index i
    | .inr i => Δ₂.index i
  numbering := fun
    | .inl i => Δ₁.numbering i
    | .inr i => Δ₂.numbering i
  cartan_eq := fun
    | .inl i => Δ₁.cartan_eq i
    | .inr i => Δ₂.cartan_eq i
  iso := (Δ₁.iso ⊗ᵢ Δ₂.iso) ≪≫ finiteProductSumIso _ _ ≪≫ Pi.mapIso (fun
    | .inl _ => Iso.refl _
    | .inr _ => Iso.refl _)

end TypeA2WeilProduct

/-- Two commuting closed simply connected subgroups `H` and `A` of `G`, whose Dynkin diagrams
are disjoint unions of copies of `A₂`, such that `t` factors through every closed subgroup
containing both, give a `TypeA2CentralIsogenyFactorization` of `t`: its intermediate group is
the image `D` of the multiplication map `H × A ⟶ G`, and its covering group is `H × A`. -/
theorem nonempty_typeA2CentralIsogenyFactorization_of_commuting
    (htensor : SimplyConnectedTensorStatement.{u})
    (hweil : SimplyConnectedTypeA2PowerWeilProductStatement.{u})
    (hcube : SimplyConnectedTypeA2PowerCenterCubeStatement.{u})
    {F : Type u} [Field F] {C G H A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (t : C ⟶ G)
    (h : H ⟶ G) (b : A ⟶ G) (hh : IsClosedSubgroup h) (hb : IsClosedSubgroup b)
    (hHsc : IsSimplyConnected H) (hAsc : IsSimplyConnected A)
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ H.X) (y : T ⟶ A.X),
      Commute (x ≫ h.hom.hom) (y ≫ b.hom.hom))
    (ht : ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsClosedSubgroup i →
      (∃ h' : H ⟶ D, h' ≫ i = h) → (∃ b' : A ⟶ D, b' ≫ i = b) →
        ∃ l : C ⟶ D, l ≫ i = t)
    (hH : haveI := hh.isAffineHom
      haveI := hh.locallyOfFiniteType
      ∃ (dH : TitsIndexData H) (J : Type u), dH.IsTypeA2Power J)
    (hA : haveI := hb.isAffineHom
      haveI := hb.locallyOfFiniteType
      ∃ (dA : TitsIndexData A) (J : Type u), dA.IsTypeA2Power J) :
    Nonempty (TypeA2CentralIsogenyFactorization t) := by
  have := hh.isAffineHom
  have := hh.locallyOfFiniteType
  have := hb.isAffineHom
  have := hb.locallyOfFiniteType
  obtain ⟨dH, JH, hJH⟩ := hH
  obtain ⟨dA, JA, hJA⟩ := hA
  have : IsClosedImmersion h.hom.hom.left := hh
  have : IsClosedImmersion b.hom.hom.left := hb
  have : Mono h.hom.hom := Over.mono_of_mono_left _
  have : Mono b.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom (H ⊗ A).X.hom := by
    change IsAffineHom (pullback.fst H.X.hom A.X.hom ≫ H.X.hom)
    have : IsAffineHom (pullback.fst H.X.hom A.X.hom) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom A.X.hom)
    infer_instance
  have : LocallyOfFiniteType (H ⊗ A).X.hom := by
    change LocallyOfFiniteType (pullback.fst H.X.hom A.X.hom ≫ H.X.hom)
    have : LocallyOfFiniteType (pullback.fst H.X.hom A.X.hom) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType A.X.hom)
    infer_instance
  obtain ⟨D, q, i, _, _, hi, hqi, hq⟩ :=
    affineHomImage F (H ⊗ A) G (commutingSubgroupMultiplicationHom h b hc)
  have : IsFinite (kernel (commutingSubgroupMultiplicationHom h b hc)).X.hom :=
    kernel_commutingSubgroupMultiplicationHom_isFinite h b hh hb hc
      hHsc.isSemisimple.hasFiniteCenter hAsc.isSemisimple.hasFiniteCenter
  have : QuasiCompact q.hom.hom.left := by
    have : QuasiCompact (q.hom.hom.left ≫ D.X.hom) := by
      rw [Over.w q.hom.hom]
      infer_instance
    exact QuasiCompact.of_comp _ D.X.hom
  have hqc : IsCentralIsogeny q :=
    hq.isCentralIsogeny_of_finite_subgroup inferInstance
      (isCentral_kernelι_commutingSubgroupMultiplicationHom h b hc)
  obtain ⟨l, hl⟩ := ht D i hi
    ⟨lift (𝟙 H) 0 ≫ q, by
      rw [Category.assoc, hqi, SimpleFactor.lift_zero_comp_commutingSubgroupMultiplicationHom,
        Category.id_comp]⟩
    ⟨lift 0 (𝟙 A) ≫ q, by
      rw [Category.assoc, hqi,
        SimpleFactor.lift_zero_left_comp_commutingSubgroupMultiplicationHom,
        Category.id_comp]⟩
  obtain ⟨ΔH⟩ := hweil F H hHsc dH JH hJH
  obtain ⟨ΔA⟩ := hweil F A hAsc dA JA hJA
  refine ⟨{
    target := D
    inclusion := i
    leviMap := l
    factorization := hl
    source := H ⊗ A
    isogeny := q
    isCentralIsogeny := hqc
    kernel_cube := ?_
    simplyConnected := htensor F H A hHsc hAsc
    product := ΔH.tensor ΔA }⟩
  intro K _ _ x hx
  rw [affinePointsTarget_apply] at hx
  have hμ : x ≫ (commutingSubgroupMultiplicationHom h b hc).hom.hom = 1 := by
    rw [← hqi, Grp.comp_hom_hom, ← Category.assoc, hx, MonObj.one_comp]
  have h₁ := hcube F H hHsc dH JH hJH _ _
    (commutingSubgroupMultiplication_left_mem_center h b hc x hμ)
  have h₂ := hcube F A hAsc dA JA hJA _ _
    (commutingSubgroupMultiplication_right_mem_center h b hc x hμ)
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.pow_comp, h₁, MonObj.one_comp]
  · rw [MonObj.pow_comp, h₂, MonObj.one_comp]

/-- The central `A₂` product statement for type `E₆` follows from the Levi enlargement
statement, the standard Levi complement statement and the three statements on simply connected
groups whose Dynkin diagrams are disjoint unions of copies of `A₂`. -/
theorem numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction
    (hlevi : NumberFieldTypeE6QuadraticLeviEnlargementStatement.{u})
    (hcomp : TypeE6StandardLeviComplementStatement.{u})
    (htensor : SimplyConnectedTensorStatement.{u})
    (hweil : SimplyConnectedTypeA2PowerWeilProductStatement.{u})
    (hcube : SimplyConnectedTypeA2PowerCenterCubeStatement.{u}) :
    NumberFieldTypeE6QuadraticLeviCentralProductStatement.{u} := by
  intro F _ _ G _ _ d e hsc habs hcar E _ _ _ _ hdist C t ht
  obtain ⟨C₁, c₁, f, hc₁, hred, hf, d', e', ν, ν₁, ν₃, m, m₁, m₃, hcar', hm, hm₁, hm₃,
    hν, hν₁, hν₃, hrep⟩ := hlevi F G d e hsc habs hcar E hdist C t ht
  obtain ⟨H, A, h, b, hh, hb, hHsc, hAsc, hcomm, hcont, hH, hA⟩ :=
    hcomp F E G hsc d' e' hcar' C₁ c₁ hc₁ hred ν ν₁ ν₃ m m₁ m₃ hm hm₁ hm₃ hν hν₁ hν₃ hrep
  refine nonempty_typeA2CentralIsogenyFactorization_of_commuting htensor hweil hcube t h b hh hb
    hHsc hAsc hcomm (fun D i hi hH' hA' => ?_) hH hA
  obtain ⟨c', hc'⟩ := hcont D i hi hH' hA'
  exact ⟨f ≫ c', by rw [Category.assoc, hc', hf]⟩

end Langlands.GroupScheme
