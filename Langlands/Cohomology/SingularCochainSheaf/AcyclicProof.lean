import Langlands.Cohomology.SingularCochainSheaf.AcyclicStatement
import Langlands.Cohomology.SingularCochainSheaf.FineAcyclic
import Mathlib.Topology.ShrinkingLemma
import Mathlib.SetTheory.Cardinal.Order

/-! # Acyclicity of the sheafified singular cochains on a paracompact Hausdorff space: proof -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace Langlands.Cohomology.SingularCochainSheaf

open SheafPartition

section Mult

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- The base point of a singular simplex: the image of a fixed point of the standard simplex. -/
def basePoint {Y : TopCat.{u}} {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj Y).obj n) : Y :=
  (TopCat.toSSetObjEquiv Y n σ) default

/-- Multiplication of `M`-valued singular `k`-cochains of `Y` by a function on `Y` evaluated at
the base points of simplices. -/
def multLin (Y : TopCat.{u}) (k : ℕ) (g : Y → R) :
    ((TopCat.toSSet.obj Y).obj (op ⦋k⦌) → M) →ₗ[R] ((TopCat.toSSet.obj Y).obj (op ⦋k⦌) → M) where
  toFun φ σ := g (basePoint σ) • φ σ
  map_add' φ ψ := by funext σ; exact smul_add _ _ _
  map_smul' r φ := by funext σ; exact smul_comm _ _ _

variable (X : TopCat.{u})

/-- Multiplication by a function on `X` on the presheaf of singular `k`-cochains. -/
def mult (k : ℕ) (f : X → R) : (presheafComplex R M X).X k ⟶ (presheafComplex R M X).X k where
  app U := ModuleCat.ofHom (multLin M ((Opens.toTopCat X).obj U.unop) k (fun p => f p.1))
  naturality _ _ _ := by
    ext φ
    funext σ
    rfl

lemma mult_app_apply (k : ℕ) (f : X → R) (U : Opens X)
    (φ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).obj (op ⦋k⦌) → M) σ :
    ((mult M X k f).app (op U) φ) σ = f (basePoint σ).1 • φ σ :=
  rfl

/-- Multiplication as an additive map from functions to endomorphisms. -/
def multHom (k : ℕ) : (X → R) →+ ((presheafComplex R M X).X k ⟶ (presheafComplex R M X).X k) :=
  AddMonoidHom.mk' (mult M X k) fun f g => by
    refine NatTrans.ext (funext fun U => ?_)
    ext φ
    funext σ
    exact add_smul _ _ _

lemma mult_one (k : ℕ) : mult M X k (fun _ => 1) = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ?_)
  ext φ
  funext σ
  exact one_smul _ _

lemma mult_app_eq_zero (k : ℕ) {f : X → R} {W : Opens X} (hf : ∀ y ∈ W, f y = 0)
    (V : Opens X) (hV : V ≤ W) (a : ToType (((presheafComplex R M X).X k).obj (op V))) :
    (mult M X k f).app (op V) a = 0 := by
  funext σ
  change f (basePoint σ).1 • a σ = 0
  rw [hf _ (hV (basePoint σ).2), zero_smul]

end Mult

section Sheafified

variable {R : Type u} [CommRing R] {X : TopCat.{u}}

/-- Vanishing on an open set passes from a presheaf to a sheaf along a locally surjective map
intertwining two endomorphisms. -/
lemma vanishesOn_of_locallySurjective {P : X.Presheaf (ModuleCat.{u} R)}
    {Q : TopCat.Sheaf (ModuleCat.{u} R) X} (π : P ⟶ Q.obj)
    (hπ : TopCat.Presheaf.IsLocallySurjective π) {φP : P ⟶ P} {φQ : Q ⟶ Q}
    (hcomm : π ≫ φQ.hom = φP ≫ π) {W : Opens X}
    (h : ∀ V : Opens X, V ≤ W → ∀ a : ToType (P.obj (op V)), φP.app (op V) a = 0) :
    VanishesOn φQ W := by
  intro V hV q
  have hloc : ∀ x : V, ∃ (V' : Opens X) (e : ToType (P.obj (op V'))) (hV' : V' ≤ V),
      (x : X) ∈ V' ∧ π.app (op V') e = res Q hV' q := fun x => by
    obtain ⟨V', hV', ⟨e, he⟩, hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff π).mp hπ V q x.1 x.2
    exact ⟨V', e, hV', hx, he⟩
  choose V' e hV' hx he using hloc
  refine TopCat.Sheaf.eq_of_locally_eq' Q V' V (fun x => homOfLE (hV' x))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) _ _ fun x => ?_
  have key : φQ.hom.app (op (V' x)) (res Q (hV' x) q) = 0 := by
    rw [← he x]
    change (π ≫ φQ.hom).app _ (e x) = 0
    rw [hcomm]
    change π.app _ (φP.app _ (e x)) = 0
    rw [h (V' x) ((hV' x).trans hV) (e x), map_zero]
  change res Q (hV' x) (φQ.hom.app (op V) q) = res Q (hV' x) 0
  rw [← res_naturality, key]
  exact (map_zero (ConcreteCategory.hom (Q.obj.map (homOfLE (hV' x)).op))).symm

end Sheafified

section SheafMult

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (X : TopCat.{u})

/-- Multiplication by a function on the sheafified singular `k`-cochains. -/
def sheafMult (k : ℕ) (f : X → R) : (sheafComplex R M X).X k ⟶ (sheafComplex R M X).X k :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map (mult M X k f)

/-- `sheafMult` as an additive map. -/
def sheafMultHom (k : ℕ) : (X → R) →+ ((sheafComplex R M X).X k ⟶ (sheafComplex R M X).X k) :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapAddHom).comp
    (multHom M X k)

lemma sheafMultHom_apply (k : ℕ) (f : X → R) : sheafMultHom M X k f = sheafMult M X k f :=
  rfl

lemma sheafMult_one (k : ℕ) : sheafMult M X k (fun _ => 1) = 𝟙 _ := by
  rw [sheafMult, mult_one]
  exact (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map_id _

lemma vanishesOn_sheafMult (k : ℕ) {f : X → R} {W : Opens X} (hf : ∀ y ∈ W, f y = 0) :
    VanishesOn (sheafMult M X k f) W :=
  vanishesOn_of_locallySurjective (toSheafify (Opens.grothendieckTopology X) _)
    (Presheaf.isLocallySurjective_toSheafify' (Opens.grothendieckTopology X)
      ((presheafComplex R M X).X k))
    (toSheafify_naturality (Opens.grothendieckTopology X) (mult M X k f)).symm
    (mult_app_eq_zero M X k hf)

end SheafMult

section Partitions

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (X : TopCat.{u})

/-- On a paracompact Hausdorff space, every sheafified singular cochain sheaf has partitions of
unity subordinate to every locally finite open cover. -/
theorem hasPartitions_sheafComplex [T2Space X] [ParacompactSpace X] (k : ℕ) :
    HasPartitions ((sheafComplex R M X).X k) := by
  classical
  intro U hcov hlf
  obtain ⟨v, hvcov, hvo, hvcl⟩ := exists_subset_iUnion_closure_subset (s := Set.univ)
    isClosed_univ (fun i => (U i).isOpen) (fun x _ => hlf.point_finite x) (by rw [hcov])
  obtain ⟨lo, hwf⟩ := exists_wellFoundedLT X
  let A : X → Set X := fun i => v i \ ⋃ j, ⋃ (_ : j < i), v j
  let χ : X → X → R := fun i => Set.indicator (A i) (fun _ => 1)
  have hAU : ∀ i, A i ⊆ U i := fun i y hy => hvcl i (subset_closure hy.1)
  have huniq : ∀ y : X, ∃ i, y ∈ A i ∧ ∀ j, y ∈ A j → j = i := fun y => by
    have hs : {i | y ∈ v i}.Nonempty := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hvcov (Set.mem_univ y))
      exact ⟨i, hi⟩
    have hwf' : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
    let i₀ := hwf'.min {i | y ∈ v i} hs
    have hi₀ : y ∈ v i₀ := hwf'.min_mem _ hs
    have hmin : ∀ j, y ∈ v j → ¬ j < i₀ := fun j hj =>
      hwf'.not_lt_min {i | y ∈ v i} (show j ∈ {i | y ∈ v i} from hj)
    refine ⟨i₀, ⟨hi₀, ?_⟩, fun j hj => ?_⟩
    · simp only [Set.mem_iUnion, not_exists]
      exact fun j hj hyj => hmin j hyj hj
    · rcases lt_trichotomy j i₀ with h | h | h
      · exact absurd h (hmin j hj.1)
      · exact h
      · exact absurd (Set.mem_iUnion₂.2 ⟨i₀, h, hi₀⟩) hj.2
  refine ⟨⟨fun i => sheafMult M X k (χ i), fun i => ?_, fun x => ?_⟩⟩
  · refine ⟨closure (v i), isClosed_closure, hvcl i, fun W hW => ?_⟩
    refine vanishesOn_sheafMult M X k fun y hy => ?_
    have hyA : y ∉ A i := fun h => Set.disjoint_left.1 hW hy (subset_closure h.1)
    simp [χ, Set.indicator_of_notMem hyA]
  · obtain ⟨t, ht, hfin⟩ := hlf x
    obtain ⟨t', ht't, ht'o, hxt'⟩ := mem_nhds_iff.1 ht
    refine ⟨⟨t', ht'o⟩, hxt', hfin.toFinset, fun i hi => ?_, ?_⟩
    · refine vanishesOn_sheafMult M X k fun y hy => ?_
      have hyA : y ∉ A i := fun h => hi (hfin.mem_toFinset.2 ⟨y, hAU i h, ht't hy⟩)
      simp [χ, Set.indicator_of_notMem hyA]
    · have e : (∑ i ∈ hfin.toFinset, sheafMult M X k (χ i)) - 𝟙 _ =
          sheafMult M X k ((∑ i ∈ hfin.toFinset, χ i) - fun _ => 1) := by
        rw [← sheafMult_one, ← sheafMultHom_apply, ← sheafMultHom_apply, map_sub, map_sum]
        rfl
      rw [e]
      refine vanishesOn_sheafMult M X k fun y hy => ?_
      obtain ⟨i₀, hi₀, hu⟩ := huniq y
      have hmem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨y, hAU i₀ hi₀, ht't hy⟩
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem i₀ hmem
        (fun j _ hj => Set.indicator_of_notMem (fun h => hj (hu j h)) _)]
      simp [Set.indicator_of_mem hi₀]

end Partitions

end Langlands.Cohomology.SingularCochainSheaf

namespace Langlands.Cohomology

open SingularCochainSheaf

/-- On a paracompact Hausdorff space, the terms of the sheafified singular cochain complex have
no higher ordinary cohomology. -/
theorem singularCochainSheafAcyclic : SingularCochainSheafAcyclicStatement.{u} := by
  intro X _ _ R _ M k q
  exact SheafPartition.isZero_ordinaryCohomology_succ_of_hasPartitions q _
    (hasPartitions_sheafComplex M X k)

end Langlands.Cohomology
