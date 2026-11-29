import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.TamePuncturedLineReduction
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.HomotopyExactSequence

/-!
# Generation of the tame covers of the punctured line

Over a finite field `k`, an element of `π₁(𝔾_m)` acting trivially on the Kummer covers and on the
constant covers acts trivially on every cover tame at `0` and `∞`
(`coverKernel_kummerOrConstant_le_tame`), assuming `GeometricTameKummerCofinalityStatement`. This
is statement (A) of `tamePuncturedLineEquivalence_of`, the geometric half of Laumon (1987),
Lemme (2.2.2.1), through the constant-field exact sequence of Katz (1986), (1.1.4)–(1.1.5).

The proof works at a geometric point with values in `k̄ = AlgebraicClosure k` of the geometric
fibre of `𝔾_m`, reached by a path (`coverKernel_le_of_iso`). An element acting trivially on the
constant covers lies in the Weil group with degree zero, hence comes from the fundamental group of
the geometric fibre (weil-conjectures's `mem_range_fundamentalGroupMap_of_mem_weilGroup`; `𝔾_m` is
geometrically connected, having the rational point `x = 1`, `gmPointOne`). Through the map
`geometricFiberToGm` from the geometric fibre to `𝔾_m ⊗ k̄` it acts on the base changes of the
covers to `𝔾_m ⊗ k̄` (`smul_geometricFiberTransfer`), trivially on the Kummer covers over `k̄`
(`smul_eq_self_gmKummerCover_of_pullback`). The base change of a tame cover is tame
(`isTameCoverAt_pullback_gmBaseChange`); each of its connected components is a Kummer cover by the
cofinality statement, so the element acts trivially on it (`smul_eq_self_of_isTameCover`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Limits

namespace Langlands.Henniart.Laumon

section Connected

variable (k : Type u) [Field k]

/-- A morphism to the affine line pulling back the coordinate to a unit factors through `𝔾_m`. -/
theorem range_subset_range_gmOpen {X : Scheme.{u}} (f : X ⟶ affineLine k)
    (hf : IsUnit (f.appTop (lineCoordinate k))) :
    Set.range f ⊆ Set.range (gmOpen k).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, SetLike.mem_coe, ← Scheme.Hom.mem_preimage, gmOpen,
    Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hf]
  trivial

/-- The rational point `x = 1` of `𝔾_m`. -/
def gmPointOne : Spec (.of k) ⟶ gmOpen k :=
  IsOpenImmersion.lift (gmOpen k).ι
    (AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ => 1))
    (range_subset_range_gmOpen k _ (by
      rw [lineCoordinate, AffineSpace.homOfVector_appTop_coord]
      exact isUnit_one))

theorem gmPointOne_comp_gmStructure : gmPointOne k ≫ gmStructure k = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ affineLine k ↘ Spec (.of k))
    (IsOpenImmersion.lift_fac _ _ _)).trans (AffineSpace.homOfVector_over _ _))

/-- `𝔾_m` is geometrically connected: it is connected and has a rational point. -/
instance gmStructure_geometricallyConnected : GeometricallyConnected (gmStructure k) :=
  GeometricallyConnected.of_connectedSpace_of_section _ (gmPointOne k) (gmPointOne_comp_gmStructure k)

end Connected

section GeometricFiber

variable (k : Type u) [Field k]

/-- The geometric fibre of `𝔾_m` maps to `𝔾_m` over the algebraic closure. -/
def geometricFiberToGm :
    (gmStructure k).geometricFiber ⟶ gmOpen (AlgebraicClosure k) :=
  IsOpenImmersion.lift (gmOpen (AlgebraicClosure k)).ι
    (AffineSpace.homOfVector (gmStructure k).geometricFiberToAlgebraicClosure
      (fun _ => (gmStructure k).geometricFiberProj.appTop (gmCoordinate k)))
    (range_subset_range_gmOpen (AlgebraicClosure k) _ (by
      rw [lineCoordinate, AffineSpace.homOfVector_appTop_coord]
      exact (gmCoordinate_isUnit k).map (gmStructure k).geometricFiberProj.appTop.hom))

/-- The map `geometricFiberToGm k` lies over the projection to `𝔾_m`. -/
theorem geometricFiberToGm_comp_gmBaseChange :
    geometricFiberToGm k ≫ gmBaseChange k (AlgebraicClosure k) =
      (gmStructure k).geometricFiberProj := by
  rw [← cancel_mono (gmOpen k).ι, Category.assoc, gmBaseChange_ι, ← Category.assoc,
    geometricFiberToGm, IsOpenImmersion.lift_fac]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, lineBaseChange, AffineSpace.map_over, ← Category.assoc,
      AffineSpace.homOfVector_over, Category.assoc]
    change _ = (gmStructure k).geometricFiberProj ≫ gmStructure k
    rw [Scheme.Hom.geometricFiber_condition]
    rfl
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (AffineSpace.homOfVector _ _).appTop ((lineBaseChange k (AlgebraicClosure k)).appTop
      (lineCoordinate k)) = _
    rw [lineBaseChange_appTop_lineCoordinate, AffineSpace.homOfVector_appTop_coord]
    rfl

end GeometricFiber

section Paths

variable {C : Type*} [Category* C] {F F' : C ⥤ FintypeCat.{u}}

/-- An automorphism of a functor to finite sets transported along an isomorphism of functors. -/
theorem exists_aut_smul_iso (γ : F ≅ F') (h : Aut F) :
    ∃ h' : Aut F', ∀ X (x : F.obj X), h' • γ.hom.app X x = γ.hom.app X (h • x) :=
  ⟨Aut.of (γ.symm ≪≫ h.asIso ≪≫ γ), fun X x => by
    change γ.hom.app X (h.asIso.hom.app X (γ.inv.app X (γ.hom.app X x))) = _
    rw [show γ.inv.app X (γ.hom.app X x) = x from ConcreteCategory.congr_hom (γ.hom_inv_id_app X) x]
    rfl⟩

/-- The inclusion of two kernels of actions on covers does not depend on the base point: the
fibre functors at two geometric points of a connected scheme are isomorphic. -/
theorem coverKernel_le_of_iso {Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω]
    [Field Ω'] [IsSepClosed Ω'] {s : Spec (.of Ω) ⟶ Y} {s' : Spec (.of Ω') ⟶ Y}
    (γ : Scheme.FiniteEtale.fiber s ≅ Scheme.FiniteEtale.fiber s')
    (P Q : ObjectProperty Y.FiniteEtale) (h : coverKernel s' P ≤ coverKernel s' Q) :
    coverKernel s P ≤ coverKernel s Q := by
  intro g hg E hE x
  obtain ⟨g', hg'⟩ := exists_aut_smul_iso γ g
  have hinj : Function.Injective (γ.hom.app E) :=
    ((ConcreteCategory.isIso_iff_bijective (γ.hom.app E)).1 inferInstance).1
  have hP : g' ∈ coverKernel s' P := fun E' hE' y => by
    obtain ⟨y, rfl⟩ : ∃ y', γ.hom.app E' y' = y :=
      ⟨γ.inv.app E' y, ConcreteCategory.congr_hom (γ.inv_hom_id_app E') y⟩
    rw [hg', hg E' hE' y]
  apply hinj
  rw [← hg']
  exact h hP E hE _

end Paths

section Generation

variable (k : Type u) [Field k]

local notation "κ" => AlgebraicClosure k

/-- The comparison `j^*(β^*E) → proj^*E` of base changes along
`j = geometricFiberToGm k` and `β = gmBaseChange k κ`, with `j ≫ β = proj`. -/
def pullbackGeometricFiberToGmComparison (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    (Scheme.FiniteEtale.pullback (geometricFiberToGm k)).obj
        ((Scheme.FiniteEtale.pullback (gmBaseChange k κ)).obj E) ⟶
      (Scheme.FiniteEtale.pullback (gmStructure k).geometricFiberProj).obj E :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gmBaseChange k κ)
          pullback.condition).trans ((Category.assoc _ _ _).trans
            (congrArg (pullback.snd _ _ ≫ ·) (geometricFiberToGm_comp_gmBaseChange k))))))))
    (pullback.lift_snd _ _ _))

/-- The geometric fibre of `𝔾_m` is connected. -/
theorem connectedSpace_geometricFiber : ConnectedSpace (gmStructure k).geometricFiber :=
  GeometricallyConnected.geometrically_connectedSpace (f := gmStructure k)
    (Scheme.specAlgebraicClosure k).hom (gmStructure k).geometricFiberProj
    (gmStructure k).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)

variable {k}

theorem geometricFiberToGm_point_comp (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber) :
    (t ≫ geometricFiberToGm k) ≫ gmBaseChange k κ = t ≫ (gmStructure k).geometricFiberProj :=
  (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (geometricFiberToGm_comp_gmBaseChange k))

/-- The bijection from the fibre at `t ≫ j` of the base change `β^*E` to the fibre at
`t ≫ proj` of `E`, `j = geometricFiberToGm k`, `β = gmBaseChange k κ`. -/
def geometricFiberTransfer (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (z : (Scheme.FiniteEtale.fiber (t ≫ geometricFiberToGm k)).obj
      ((Scheme.FiniteEtale.pullback (gmBaseChange k κ)).obj E)) :
    (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj)).obj E :=
  Scheme.FiniteEtale.fiberMk _ E (z.left ≫ pullback.fst E.obj.hom (gmBaseChange k κ))
    ((Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gmBaseChange k κ)
        (Scheme.FiniteEtale.fiber_left_comp _ z)).trans (geometricFiberToGm_point_comp t)))))

theorem geometricFiberTransfer_injective (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    Function.Injective (geometricFiberTransfer t E) := by
  intro z₁ z₂ h
  apply Scheme.FiniteEtale.fiber_ext
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left h
  · exact (Scheme.FiniteEtale.fiber_left_comp _ z₁).trans
      (Scheme.FiniteEtale.fiber_left_comp _ z₂).symm

theorem geometricFiberTransfer_surjective (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    Function.Surjective (geometricFiberTransfer t E) := fun u =>
  ⟨Scheme.FiniteEtale.fiberMk _ _ (pullback.lift u.left (t ≫ geometricFiberToGm k)
      ((Scheme.FiniteEtale.fiber_left_comp _ u).trans (geometricFiberToGm_point_comp t).symm))
      (pullback.lift_snd _ _ _),
    Scheme.FiniteEtale.fiber_ext _ (pullback.lift_fst _ _ _)⟩

theorem pullbackGeometricFiberToGmComparison_fst (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    (pullbackGeometricFiberToGmComparison k E).hom.left ≫
        pullback.fst E.obj.hom (gmStructure k).geometricFiberProj =
      pullback.fst _ (geometricFiberToGm k) ≫ pullback.fst E.obj.hom (gmBaseChange k κ) :=
  pullback.lift_fst _ _ _

/-- **Transfer of the geometric fundamental group to `𝔾_m ⊗ k̄`.** If `h'` acts on the fibres at
`t ≫ proj` of the covers of `𝔾_m` as `h` acts on the fibres at `t` of their base changes to the
geometric fibre, then `h'` acts on them as `pullbackPathHom j t h` acts on the fibres at `t ≫ j`
of their base changes to `𝔾_m ⊗ k̄`. -/
theorem smul_geometricFiberTransfer (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber)
    (h' : Aut (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj)))
    (h : Aut (Scheme.FiniteEtale.fiber t))
    (hh : ∀ (E : (gmOpen k : Scheme.{u}).FiniteEtale)
      (y : (Scheme.FiniteEtale.fiber t).obj
        ((Scheme.FiniteEtale.pullback (gmStructure k).geometricFiberProj).obj E)),
      h' • (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E y =
        (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E
          (h • y))
    (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (z : (Scheme.FiniteEtale.fiber (t ≫ geometricFiberToGm k)).obj
      ((Scheme.FiniteEtale.pullback (gmBaseChange k κ)).obj E)) :
    h' • geometricFiberTransfer t E z =
      geometricFiberTransfer t E
        (Scheme.FiniteEtale.pullbackPathHom (geometricFiberToGm k) t h • z) := by
  let c := pullbackGeometricFiberToGmComparison k E
  let z' : (Scheme.FiniteEtale.fiber t).obj ((Scheme.FiniteEtale.pullback (geometricFiberToGm k)).obj
      ((Scheme.FiniteEtale.pullback (gmBaseChange k κ)).obj E)) :=
    (Scheme.FiniteEtale.pullbackFiberIso (geometricFiberToGm k) t).inv.app _ z
  let w := (Scheme.FiniteEtale.fiber t).map c z'
  have hw : (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E w =
      geometricFiberTransfer t E z :=
    Scheme.FiniteEtale.fiber_ext _ ((Category.assoc _ _ _).trans
      ((congrArg (z'.left ≫ ·) (pullbackGeometricFiberToGmComparison_fst E)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pullback.fst E.obj.hom (gmBaseChange k κ)) (pullback.lift_fst _ _ _)))))
  have hw' : (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E
      (h • w) = geometricFiberTransfer t E
        (Scheme.FiniteEtale.pullbackPathHom (geometricFiberToGm k) t h • z) := by
    rw [PreGaloisCategory.mulAction_naturality]
    exact Scheme.FiniteEtale.fiber_ext _ ((Category.assoc _ _ _).trans
      ((congrArg ((h • z').left ≫ ·) (pullbackGeometricFiberToGmComparison_fst E)).trans
        (Category.assoc _ _ _).symm))
  rw [← hw, hh, hw']

/-- The base change of the Kummer cover over `k` controls the Kummer cover over `L`: an element of
the fundamental group of `𝔾_m ⊗ L` acting trivially on the fibre of the former acts trivially on the
fibre of the latter. -/
theorem smul_eq_self_gmKummerCover_of_pullback {L : Type u} [Field L] [Algebra k L]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t₀ : Spec (.of Ω) ⟶ gmOpen L)
    (g : Aut (Scheme.FiniteEtale.fiber t₀)) (n : ℕ) [NeZero n] (hn : ¬ ringChar k ∣ n)
    (hg : ∀ w : (Scheme.FiniteEtale.fiber t₀).obj
      ((Scheme.FiniteEtale.pullback (gmBaseChange k L)).obj (gmKummerCover k n hn)), g • w = w)
    (x : (Scheme.FiniteEtale.fiber t₀).obj
      (gmKummerCover L n (not_ringChar_dvd_of_algebra k L n hn))) : g • x = x :=
  fiber_map_gmKummerCoverToPullback_injective (k := k) (hn := hn) t₀
    (by rw [← PreGaloisCategory.mulAction_naturality, hg])

/-- **Tame covers over an algebraically closed field and the Kummer covers.** Assuming the
geometric cofinality of the Kummer covers, an element of the fundamental group of `𝔾_m` over an
algebraically closed field acting trivially on the fibres of the Kummer covers acts trivially on the
fibre of every cover tame at `0` and `∞`: every point of such a fibre lies on a connected component,
which is tame, hence isomorphic to a Kummer cover. -/
theorem smul_eq_self_of_isTameCover (hcof : GeometricTameKummerCofinalityStatement.{u})
    {κ' : Type u} [Field κ'] [IsAlgClosed κ'] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t₀ : Spec (.of Ω) ⟶ gmOpen κ') (g : Aut (Scheme.FiniteEtale.fiber t₀))
    (hg : ∀ (n : ℕ) [NeZero n] (hn : ¬ ringChar κ' ∣ n)
      (x : (Scheme.FiniteEtale.fiber t₀).obj (gmKummerCover κ' n hn)), g • x = x)
    (Q : (gmOpen κ' : Scheme.{u}).FiniteEtale) (h0 : IsTameCoverAt κ' .zero Q)
    (h1 : IsTameCoverAt κ' .infinity Q) (z : (Scheme.FiniteEtale.fiber t₀).obj Q) :
    g • z = z := by
  obtain ⟨Y, i, y, hy, hYc, hmono⟩ :=
    PreGaloisCategory.fiber_in_connected_component (Scheme.FiniteEtale.fiber t₀) Q z
  have hsub : ∀ e, IsTameCoverAt κ' e Q → IsTameCoverAt κ' e Y := fun e hQ σ hσ a => by
    have hinj : Function.Injective ((Scheme.FiniteEtale.fiber (gmEndPoint κ' e)).map i) :=
      ConcreteCategory.injective_of_mono_of_preservesPullback _
    apply hinj
    rw [← PreGaloisCategory.mulAction_naturality]
    exact hQ σ hσ _
  obtain ⟨n, _, hn, ⟨φ⟩⟩ := (hcof κ').2 Y hYc (hsub _ h0) (hsub _ h1)
  have hy' : (Scheme.FiniteEtale.fiber t₀).map φ.hom ((Scheme.FiniteEtale.fiber t₀).map φ.inv y) =
      y :=
    ConcreteCategory.congr_hom ((Scheme.FiniteEtale.fiber t₀).mapIso φ).inv_hom_id y
  rw [← hy, ← hy', PreGaloisCategory.mulAction_naturality, PreGaloisCategory.mulAction_naturality,
    hg n hn]

/-- **(A) at a geometric point with values in `k̄`.** Over a finite field, assuming the geometric
cofinality of the Kummer covers, an element of `π₁(𝔾_m)` acting trivially on the Kummer covers and
on the constant covers acts trivially on every cover tame at `0` and `∞`. -/
theorem coverKernel_le_tame_of_geometricPoint (hcof : GeometricTameKummerCofinalityStatement.{u})
    [Finite k] (t : Spec (.of κ) ⟶ (gmStructure k).geometricFiber) :
    coverKernel (t ≫ (gmStructure k).geometricFiberProj) (IsKummerOrConstantCover k) ≤
      coverKernel (t ≫ (gmStructure k).geometricFiberProj)
        (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E) := by
  have := connectedSpace_geometricFiber k
  intro h' hh' E hE u
  obtain ⟨G, _, _⟩ :=
    Scheme.FiniteEtale.exists_isFundamentalGroup (t ≫ (gmStructure k).geometricFiberProj)
  obtain ⟨G', _, _⟩ := Scheme.FiniteEtale.exists_isFundamentalGroup t
  let g := (PreGaloisCategory.toAutMulEquiv
    (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj)) G).symm h'
  have hg (P : (gmOpen k : Scheme.{u}).FiniteEtale)
      (y : (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj)).obj P) :
      g • y = h' • y := by
    rw [← PreGaloisCategory.toAut_hom_app_apply, ← PreGaloisCategory.toAutMulEquiv_apply,
      MulEquiv.apply_symm_apply]
    rfl
  have hW : (g, (1 : Multiplicative ℤ)) ∈ Scheme.FiniteEtale.weilGroup (gmStructure k)
      (t ≫ (gmStructure k).geometricFiberProj) G := by
    rw [Scheme.FiniteEtale.mem_weilGroup_iff]
    intro A y
    rw [hg]
    simp only [toAdd_one, zpow_zero, Equiv.Perm.one_apply]
    exact hh' _ (Or.inr ⟨A, rfl⟩) y
  obtain ⟨g₂, hg₂⟩ := Scheme.FiniteEtale.mem_range_fundamentalGroupMap_of_mem_weilGroup
    (gmStructure k) (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t)
    G' G g hW
  let h := PreGaloisCategory.toAut (Scheme.FiniteEtale.fiber t) G' g₂
  have hh : ∀ (E : (gmOpen k : Scheme.{u}).FiniteEtale)
      (y : (Scheme.FiniteEtale.fiber t).obj
        ((Scheme.FiniteEtale.pullback (gmStructure k).geometricFiberProj).obj E)),
      h' • (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E y =
        (Scheme.FiniteEtale.pullbackFiberIso (gmStructure k).geometricFiberProj t).hom.app E
          (h • y) := fun E y => by
    rw [← hg, ← hg₂, Scheme.FiniteEtale.fundamentalGroupMap_smul]
    exact congrArg _ (PreGaloisCategory.toAut_hom_app_apply _ _ _).symm
  let h₃ := Scheme.FiniteEtale.pullbackPathHom (geometricFiberToGm k) t h
  have hK : ∀ (n : ℕ) [NeZero n] (hn : ¬ ringChar k ∣ n) (w : (Scheme.FiniteEtale.fiber
      (t ≫ geometricFiberToGm k)).obj
        ((Scheme.FiniteEtale.pullback (gmBaseChange k κ)).obj (gmKummerCover k n hn))),
      h₃ • w = w := by
    intro n _ hn w
    apply geometricFiberTransfer_injective t _
    rw [← smul_geometricFiberTransfer t h' h hh]
    exact hh' _ (Or.inl ⟨n, inferInstance, hn, rfl⟩) _
  have hKκ : ∀ (n : ℕ) [NeZero n] (hn : ¬ ringChar κ ∣ n)
      (x : (Scheme.FiniteEtale.fiber (t ≫ geometricFiberToGm k)).obj (gmKummerCover κ n hn)),
      h₃ • x = x := by
    intro n _ hn x
    have hn' : ¬ ringChar k ∣ n := by rwa [Algebra.ringChar_eq k κ]
    exact smul_eq_self_gmKummerCover_of_pullback (k := k) _ h₃ n hn' (hK n hn') x
  obtain ⟨z, rfl⟩ := geometricFiberTransfer_surjective t E u
  rw [smul_geometricFiberTransfer t h' h hh]
  exact congrArg _ (smul_eq_self_of_isTameCover hcof _ h₃ hKκ _
    (isTameCoverAt_pullback_gmBaseChange k κ .zero E hE.1)
    (isTameCoverAt_pullback_gmBaseChange k κ .infinity E hE.2) z)

/-- **(A), generation of the tame covers** (Laumon, Lemme (2.2.2.1); Katz (1.1.4)–(1.2.3)). Over a
finite field, assuming the geometric cofinality of the Kummer covers, an element of `π₁(𝔾_m)` at
the geometric point of an end acting trivially on the Kummer covers and on the constant covers
acts trivially on every cover tame at `0` and `∞`. -/
theorem coverKernel_kummerOrConstant_le_tame (hcof : GeometricTameKummerCofinalityStatement.{u})
    [Finite k] (e : FourierEnd) :
    coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k) ≤
      coverKernel (gmEndPoint k e)
        (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E) := by
  have := connectedSpace_geometricFiber k
  obtain ⟨t, -⟩ :=
    (gmStructure k).geometricFiberToAlgebraicClosure.exists_comp_eq_id_of_isAlgClosed
  obtain ⟨γ⟩ := PreGaloisCategory.nonempty_iso_of_fiberFunctor
    (Scheme.FiniteEtale.fiber (gmEndPoint k e))
    (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj))
  exact coverKernel_le_of_iso γ _ _ (coverKernel_le_tame_of_geometricPoint hcof t)

end Generation

end Langlands.Henniart.Laumon
