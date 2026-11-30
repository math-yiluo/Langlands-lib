import Langlands.Correspondence.Laumon.LocalTermsSwan
import WeilConjectures.WeilSheaf.LisseLocusDimension

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Topology

open TopologicalSpace

/-- In an irreducible Noetherian quasi-sober `T₀` space of dimension at most one, the complement
of a nonempty open subset is finite: each of its points is closed, and it is a finite union of
irreducible closed subsets, each the closure of its generic point. -/
theorem finite_compl_of_topologicalKrullDim_le_one {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] [T0Space T] [IrreducibleSpace T]
    (hT : topologicalKrullDim T ≤ 1) {U : Set T} (hU : IsOpen U) (hne : U.Nonempty) :
    Uᶜ.Finite := by
  have key : ∀ x ∈ Uᶜ, IsClosed ({x} : Set T) := by
    intro x hx
    rw [topologicalKrullDim, Order.krullDim_le_one_iff] at hT
    let Z : IrreducibleCloseds T :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    rcases hT Z with hmin | hmax
    · rw [← closure_subset_iff_isClosed]
      intro y hy
      let Y : IrreducibleCloseds T :=
        ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hYZ : Y ≤ Z := SetLike.coe_subset_coe.1
        (closure_minimal (Set.singleton_subset_iff.2 hy) isClosed_closure)
      have hxy : x ∈ closure {y} := SetLike.coe_subset_coe.2 (hmin hYZ) (subset_closure rfl)
      exact ((specializes_iff_mem_closure.2 hy).antisymm
        (specializes_iff_mem_closure.2 hxy)).eq.symm
    · exfalso
      let V : IrreducibleCloseds T :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
      have hVZ : V ≤ Z := hmax (SetLike.coe_subset_coe.1 (Set.subset_univ _))
      obtain ⟨u, hu⟩ := hne
      have hu' : u ∈ closure ({x} : Set T) := SetLike.coe_subset_coe.2 hVZ (Set.mem_univ u)
      obtain ⟨_, hxU, rfl⟩ := mem_closure_iff.1 hu' U hU hu
      exact hx hxU
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hU.isClosed_compl
  rw [hSU]
  refine hSf.sUnion fun t ht ↦ ?_
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hζU : ζ ∈ ⋃₀ S := ⟨t, ht, hζ.mem⟩
  rw [← hSU] at hζU
  rw [← isGenericPoint_def.1 hζ, (key ζ hζU).closure_eq]
  exact Set.finite_singleton ζ

/-- On an integral scheme smooth of relative dimension one over a field, of finite type, the
complement of a nonempty open subset is finite. -/
theorem finite_compl_of_smoothOfRelativeDimension_one {k : Type u} [Field k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] :
    (U : Set X.left)ᶜ.Finite := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
  refine finite_compl_of_topologicalKrullDim_le_one ?_ U.isOpen ⟨x, hx⟩
  simpa using topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1

end Topology

section Sheaves

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The cohomology sheaves of a bounded constructible complex vanish outside a finite range of
degrees. -/
theorem exists_isZero_curveCohomologySheaf (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (curveCohomologySheaf ℓ X K i) := by
  obtain ⟨⟨a, b, h⟩, -⟩ := (ProEtale.mem_boundedConstructible_iff _ _).1 K.property
  exact ⟨a, b, fun i hi ↦ Functor.map_isZero _ (h i hi)⟩

/-- The cohomology sheaves of a bounded constructible complex on a Noetherian scheme are
constructible. -/
theorem isAdicConstructibleSheaf_curveCohomologySheaf [TopologicalSpace.NoetherianSpace X]
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    ProEtale.IsAdicConstructibleSheaf (curveCohomologySheaf ℓ X K i) := by
  obtain ⟨-, h⟩ := (ProEtale.mem_boundedConstructible_iff _ _).1 K.property
  refine ProEtale.isAdicConstructibleSheaf_of_isConstructibleModuleObject ?_
  exact (h i).of_iso ((ProEtale.adicSheafEquivCondensedMod ℓ X).counitIso.app _).symm

variable [IsIntegral X]

/-- The generic geometric stalk of the zero sheaf is zero. -/
theorem isZero_genericStalk {F : ProEtale.AdicSheaf ℓ X} (hF : IsZero F) :
    IsZero (genericStalk ℓ X F) := by
  unfold genericStalk
  exact Functor.map_isZero _ (Functor.map_isZero _ (Functor.map_isZero _ hF))

/-- The generic geometric stalk of a constructible sheaf is finite-dimensional. -/
theorem finiteDimensional_genericStalk {F : ProEtale.AdicSheaf ℓ X}
    (hF : ProEtale.IsAdicConstructibleSheaf F) :
    FiniteDimensional (PadicAlgCl ℓ) (genericStalk ℓ X F) :=
  (hF.upperStar (genericGeometricPoint X)).finiteDimensional_globalSections

/-- Only finitely many cohomology sheaves of a bounded constructible complex have a nonzero
generic geometric stalk. -/
theorem finite_support_finrank_genericStalk (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (Function.support fun i : ℤ ↦ Module.finrank (PadicAlgCl ℓ)
      (genericStalk ℓ X (curveCohomologySheaf ℓ X K i))).Finite := by
  obtain ⟨a, b, h⟩ := exists_isZero_curveCohomologySheaf ℓ X K
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  have : Subsingleton (genericStalk ℓ X (curveCohomologySheaf ℓ X K i)) :=
    ModuleCat.subsingleton_of_isZero (isZero_genericStalk ℓ X (h i hab))
  exact hi Module.finrank_zero_of_subsingleton

/-- At every point, only finitely many cohomology sheaves of a bounded constructible complex
have a nonzero Swan conductor. -/
theorem finite_support_sheafSwan (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X) :
    (Function.support fun i : ℤ ↦ sheafSwan X ℓ (curveCohomologySheaf ℓ X K i) z).Finite := by
  obtain ⟨a, b, h⟩ := exists_isZero_curveCohomologySheaf ℓ X K
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  exact hi (sheafSwan_eq_zero_of_isZero (h i hab) z)

/-- On a Noetherian integral scheme, the cohomology sheaves of a bounded constructible complex
are all lisse on one nonempty open subset: each is lisse on a dense open, only finitely many are
nonzero, and the zero sheaf is lisse. -/
theorem exists_isAdicLisseSheaf_curveCohomologySheaf [TopologicalSpace.NoetherianSpace X]
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ∃ U : X.Opens, Nonempty U ∧
      ∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K i)) := by
  obtain ⟨a, b, h⟩ := exists_isZero_curveCohomologySheaf ℓ X K
  choose V hVd hVl using fun i ↦
    (isAdicConstructibleSheaf_curveCohomologySheaf ℓ X K i).exists_dense_isAdicLisseSheaf
  have hne : ∀ s : Finset ℤ, ((s.inf V : X.Opens) : Set X).Nonempty := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.inf_insert, TopologicalSpace.Opens.coe_inf]
      exact nonempty_preirreducible_inter (V i).isOpen (s.inf V).isOpen (hVd i).nonempty ih
  obtain ⟨x, hx⟩ := hne (Finset.Icc a b)
  refine ⟨(Finset.Icc a b).inf V, ⟨⟨x, hx⟩⟩, fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.Icc a b
  · have hle : (Finset.Icc a b).inf V ≤ V i := Finset.inf_le hi
    exact (hVl i).upperStar_of_comp (X.homOfLE_ι hle)
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    exact ProEtale.IsAdicLisseSheaf.of_isZero (Functor.map_isZero _ (h i hi))

end Sheaves

section WeilBounds

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- The cohomology sheaves of a Weil complex vanish outside a finite range of degrees. -/
theorem exists_isZero_weilHomologySheaf (M : WeilComplex k₀ l X) :
    ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero ((WeilComplex.homologySheaf i).obj M) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := M.property.1
  refine ⟨a, b, fun i hi ↦ ?_⟩
  refine IsZero.of_full_of_faithful_of_isZero (WeilSheaf.objectProperty k₀ l X).ι _ ?_
  rcases hi with hi | hi
  · exact (DerivedCategory.isGE_iff M.obj a).1 ha i hi
  · exact (DerivedCategory.isLE_iff M.obj b).1 hb i hi

/-- The stalk of the zero Weil sheaf at a closed point has dimension zero. -/
theorem finrank_stalk_eq_zero {G : WeilSheaf k₀ l X} (hG : IsZero G) (x : X.finitePoints) :
    Module.finrank (PadicAlgCl l) (G.stalk x).carrier = 0 := by
  have h := WeilSheaf.isZero_iff_isZero_carrier.1 hG
  have h' : IsZero ((WeilCoefficients.toModuleCat l).obj (G.stalkObj
      (Scheme.Hom.geometricFiberPointOfFinitePoint (X ↘ Spec (CommRingCat.of k₀)) x))) := by
    unfold WeilSheaf.stalkObj
    apply Functor.map_isZero
    apply Functor.map_isZero
    apply Functor.map_isZero
    exact Functor.map_isZero (ProEtale.AdicSheaf.forget _) h
  have : Subsingleton (G.stalk x).carrier := ModuleCat.subsingleton_of_isZero h'
  exact Module.finrank_zero_of_subsingleton

/-- The global sections of the zero Weil sheaf have dimension zero. -/
theorem finrank_globalSections_eq_zero [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))] {G : WeilSheaf k₀ l X} (hG : IsZero G) :
    Module.finrank (PadicAlgCl l) G.globalSections.carrier = 0 := by
  have h := WeilSheaf.isZero_iff_isZero_carrier.1 hG
  have h' : IsZero ((WeilCoefficients.toModuleCat l).obj
      ((Sheaf.Γ (Scheme.ProEt.topology (X ↘ Spec (CommRingCat.of k₀)).geometricFiber)
        (WeilCoefficients l)).obj G.obj.carrier.X)) := by
    apply Functor.map_isZero
    apply Functor.map_isZero
    exact Functor.map_isZero (ProEtale.AdicSheaf.forget _) h
  have : Subsingleton G.globalSections.carrier := ModuleCat.subsingleton_of_isZero h'
  exact Module.finrank_zero_of_subsingleton

end WeilBounds

section Supports

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- At every closed point, only finitely many cohomology sheaves of the Weil realization have a
nonzero stalk. -/
theorem finite_support_stalkDimension (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (z : X.left.finitePoints) :
    (Function.support fun i : ℤ ↦ stalkDimension k ℓ X K i z).Finite := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  obtain ⟨a, b, h⟩ := exists_isZero_weilHomologySheaf ((weilRealization k ℓ X).obj K)
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  exact hi (finrank_stalk_eq_zero (h i hab) z)

/-- Only finitely many compactly supported cohomology groups of the Weil realization are
nonzero. -/
theorem finite_support_compactCohomologyDimension
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (Function.support fun n : ℤ ↦ compactCohomologyDimension k ℓ X K n).Finite := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  let : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  obtain ⟨a, b, h⟩ := exists_isZero_weilHomologySheaf
    ((WeilComplex.derivedLowerShriek k ℓ (X.left ↘ Spec (CommRingCat.of k))).obj
      ((weilRealization k ℓ X).obj K))
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  exact hi (finrank_globalSections_eq_zero (h i hab))

end Supports

end Langlands.Henniart.Laumon
