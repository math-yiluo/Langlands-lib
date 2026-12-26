import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGalleryTargets

/-! # Inversion fibers and the Whittaker equations at the original lift -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive GeneralLinear InversionProduct ClassicalTable

/-- Group the crossed directions by block inversion, specifying the product
within each fiber. Only crossed directions need to have an image. -/
def InversionFibers {A I : Type*} [DecidableEq I] (s : Finset A) (r : A → ℂ)
    (b : Finset I) (W : I → ℂˣ) : Prop :=
  ∃ f : ↥s → I, (∀ a, f a ∈ b) ∧
    ∀ i ∈ b, (∏ a ∈ s.attach with f a = i, r a.val) = (W i : ℂ)

theorem InversionFibers.product {A I : Type*} [DecidableEq I] {s : Finset A} {r : A → ℂ}
    {b : Finset I} {W : I → ℂˣ} (h : InversionFibers s r b W) :
    ∏ α ∈ s, r α = (↑(b.toList.map W).prod : ℂ) := by
  obtain ⟨f, hf, hw⟩ := h
  have hm : ∀ a ∈ s.attach, f a ∈ b := fun a _ => hf a
  rw [← List.prod_toFinset W b.nodup_toList, Finset.toList_toFinset, Units.coe_prod,
    ← Finset.prod_attach, ← Finset.prod_fiberwise_of_maps_to hm]
  exact Finset.prod_congr rfl hw

namespace WeylLift

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {U : Subgroup G} {χ : U →* ℂˣ} {ω : Module.Dual ℂ σ.Space} {t : S.ComplexDual}

namespace MeromorphicFamily

variable {w w' : WeylLift S P}

def changeLift (N : w.MeromorphicFamily σ 0) (h : w = w') : w'.MeromorphicFamily σ 0 := h ▸ N

theorem JacquetComparison.changeLift [MeasurableSpace G] {a b : JacquetCell U} {c : ℂ}
    {N : w.MeromorphicFamily σ 0} (h : N.JacquetComparison t c a b χ ω) (e : w = w') :
    (N.changeLift e).JacquetComparison t c a b χ ω := by
  subst w'
  exact h

end MeromorphicFamily

namespace CompactLabel

/-- The starting point in the original model. -/
def baseLabel (S : ParabolicPair R) : CompactLabel S := ⟨S, unitLift S, R.maximalCompact.one_mem⟩

theorem base_ratio (j : CompactLabel S) : (baseLabel S).lift.ratio j.lift = j.lift := by
  apply eq_of_rep
  change j.lift.rep * (1 : G)⁻¹ = _
  rw [inv_one, mul_one]

theorem minimal (hS : S.IsMinimal) (i : CompactLabel S) : i.pair.IsMinimal := by
  intro X hX hd hc
  have hy : R.ad i.lift.rep⁻¹ X ∈ S.splitPart := by
    refine hS _ (R.ad_mem_lieAlgebra_of_mem _ hX) ?_ ?_
    · rw [← R.ad_dagger_of_mem_maximalCompact (R.maximalCompact.inv_mem i.compact), hd]
    · intro H hH
      have hm := congrArg (R.ad i.lift.rep⁻¹) (hc _ (i.lift.split.symm ⟨H, hH⟩).property)
      rw [R.ad_map_mul, R.ad_map_mul, ← i.lift.split_eq_ad, LinearEquiv.apply_symm_apply] at hm
      exact hm
  have he := (i.lift.split.symm ⟨_, hy⟩).property
  rw [i.lift.split_symm_eq_ad, Subtype.coe_mk, ← R.ad_mul, mul_inv_cancel, R.ad_one] at he
  exact he

/-- The normalized integral with its original source and Weyl lift. -/
def DirectionSystem.atLabel (D : DirectionSystem σ) (j : CompactLabel S) :
    j.lift.MeromorphicFamily σ 0 :=
  MeromorphicFamily.changeLift (σ := σ) (D.family (baseLabel S) j) (base_ratio j)

variable [MeasurableSpace G] {j k : CompactLabel S} {D : DirectionSystem σ}
  {a b c : JacquetCell U} {r : Module.Dual ℝ S.splitPart → ℂ}

theorem DirectionSystem.atLabel_comparison
    (h : (D.family (baseLabel S) j).JacquetComparison ((baseLabel S).lift.parameter t)
      (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α) a b χ ω) :
    (D.atLabel j).JacquetComparison t
      (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α) a b χ ω :=
  MeromorphicFamily.JacquetComparison.changeLift (σ := σ) (t := t) h (base_ratio j)

/-- With the identity source label, translation gives precisely the original
left-translation operator on the source of the exceptional equation. -/
theorem TranslatedCells.left_entire (m : TranslatedCells (baseLabel S) k a c)
    (hk : (labeling S).pos (baseLabel S) = (labeling S).pos k) (hε : k.lift.Carries)
    {L} (e : EntireJacquet c χ (k.lift.act σ) ω L) :
    EntireJacquet a χ σ ω (fun x => Whittaker.functionalsComap (k.lift.left σ x hε)
      (L (k.lift.parameter x))) := by
  have h : ((baseLabel S).lift.ratio k.lift).Carries := by rw [base_ratio]; exact hε
  suffices he : (fun x => Whittaker.functionalsComap (k.lift.left σ x hε)
      (L (k.lift.parameter x))) = (fun x => Whittaker.functionalsComap (translation σ h x)
      (L (((baseLabel S).lift.ratio k.lift).parameter x))) by
    rw [he]
    exact m.entire (σ := σ) hk h e
  funext x
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  refine congrArg (L (k.lift.parameter x)).val
    (show k.lift.left σ x hε F = translation σ h x F from ?_)
  apply Subtype.ext
  funext g
  change F.val (g * k.lift.rep) = F.val (g * (k.lift.rep * (1 : G)⁻¹))
  rw [inv_one, mul_one]

namespace DirectionSystem

theorem WallComparisons.atLabel [BorelSpace G] (hJ : CuspidalJacquetExistence.{u,v,d})
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (ht : ∀ X, (t X).re = 0)
    {ℓ : σ.Space →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    {cells : CompactLabel S → JacquetCell U}
    (hc : ∀ l, ∃ B, GenericCell B l.pair (cells l) χ)
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (h : D.WallComparisons t cells χ ℓ.toLinearMap r) (j : CompactLabel S) :
    (D.atLabel j).JacquetComparison t (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α)
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap :=
  atLabel_comparison (h.minimal hJ hu hi ht hℓ (CompactLabel.minimal hp) hc m (baseLabel S) j)

variable {n : ℕ} {T : ClassicalTable n} {τ : SignedPermutation n}
  {Ω : ∀ x, Whittaker.functionals U χ (Ind S σ x)}
  {Ω' : ∀ x, Whittaker.functionals U χ (Ind j.pair (j.lift.act σ) x)}

theorem classical (h : (D.atLabel j).JacquetComparison t
    (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α) a b χ ω)
    (e : EntireJacquet a χ σ ω Ω) (e' : EntireJacquet b χ (j.lift.act σ) ω Ω')
    (hs : T.Stable τ)
    (hf : InversionFibers ((labeling S).crossings (baseLabel S) j) r
      (ClassicalTable.inversions τ) T.weight) :
    j.lift.WhittakerEquation σ t ((D.atLabel j).op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  (h.at_families e e').classical hs (ClassicalTable.inversions τ).nodup_toList
    (Finset.toList_toFinset _) hf.product

theorem exceptional (h : (D.atLabel j).JacquetComparison t
    (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α) a b χ ω)
    (m : TranslatedCells (baseLabel S) k a c)
    (hk : (labeling S).pos (baseLabel S) = (labeling S).pos k) (hε : k.lift.Carries)
    {L} (e : EntireJacquet c χ (k.lift.act σ) ω L)
    (e' : EntireJacquet b χ (j.lift.act σ) ω Ω')
    (hs : T.Stable τ)
    (hf : InversionFibers ((labeling S).crossings (baseLabel S) j) r
      (ClassicalTable.inversions τ) T.weight) :
    j.lift.ExceptionalEquation σ t k.lift hε ((D.atLabel j).op t)
      (L (k.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  (h.at_families (m.left_entire hk hε e) e').exceptional hs
    (ClassicalTable.inversions τ).nodup_toList (Finset.toList_toFinset _) hf.product

theorem twisted {W : Fin n → Fin n → ℂˣ} {p : Equiv.Perm (Fin n)}
    (h : (D.atLabel j).JacquetComparison t
      (∏ α ∈ (labeling S).crossings (baseLabel S) j, r α) a b χ ω)
    (e : EntireJacquet a χ σ ω Ω) (e' : EntireJacquet b χ (j.lift.act σ) ω Ω')
    (hs : ∀ i l, i ≠ l → W (p l).rev (p i).rev = W i l)
    (hf : InversionFibers ((labeling S).crossings (baseLabel S) j) r
      (permutationInversions n p) (fun q => W q.2 q.1 / W q.1 q.2)) :
    j.lift.WhittakerEquation σ t ((D.atLabel j).op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  (h.at_families e e').twisted hs (permutationInversions n p).nodup_toList
    (Finset.toList_toFinset _) hf.product

end DirectionSystem
end CompactLabel
end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
