import Langlands.Covering.KazhdanPatterson.GenuinePowerTensor
import Langlands.Covering.KazhdanPatterson.SpecialPair

/-! # Special pairs in a central product of groups

Let `p : ∏ᵢ Gᵢ → E` be a central product presentation of a group `E` along coefficient maps
`ιᵢ : A → Gᵢ` (`CentralProductPresentation`). For subgroups `Kᵢ ≤ Gᵢ`, `p.image K` is the image of
`∏ᵢ Kᵢ` in `E`. If `(Hᵢ, Nᵢ)` is a special pair in `Gᵢ` with kernel the range of an injective
`ιᵢ`, then `(p.image H, p.image N)` is a special pair in `E` with kernel the range of `j`.

For a block shape with at least one block, the extension of the product cocycle
`blockInternalCocycle` is such a central product of the extensions of the separate block cocycles,
and the images of products of full inverse images are full inverse images. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup
open scoped commutatorElement

universe uF uA uG uE

namespace CentralProductPresentation

variable {k : ℕ} {A : Type uA} [CommGroup A] {G : Fin k → Type uG} [∀ i, Group (G i)]
  {E : Type uE} [Group E] {ι : ∀ i, A →* G i} {j : A →* E} (p : CentralProductPresentation ι j)

/-- The image in the central product of the product of subgroups `K i` of the factors. -/
def image (K : ∀ i, Subgroup (G i)) : Subgroup E :=
  (Subgroup.pi Set.univ K).map p.projection

theorem projection_mem_image {K : ∀ i, Subgroup (G i)} {x : ∀ i, G i} (hx : ∀ i, x i ∈ K i) :
    p.projection x ∈ p.image K :=
  Subgroup.mem_map_of_mem _ fun i _ => hx i

theorem image_mono {K K' : ∀ i, Subgroup (G i)} (h : ∀ i, K i ≤ K' i) :
    p.image K ≤ p.image K' :=
  Subgroup.map_mono fun _ hx i hi => h i (hx i hi)

/-- Every coefficient `j a` is the projection of a tuple of coefficients of the factors. -/
theorem exists_coefficients_eq (a : A) :
    ∃ t : Fin k → A, p.projection (fun i => ι i (t i)) = j a := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hne
  · refine ⟨1, ?_⟩
    obtain ⟨x, hx⟩ := p.surjective (j a)
    rw [← hx]
    congr 1
    funext i
    exact (IsEmpty.false i).elim
  · obtain ⟨i₀⟩ := hne
    refine ⟨Pi.mulSingle i₀ a, ?_⟩
    rw [p.project_coefficients, Fintype.prod_pi_mulSingle']

theorem coefficient_mem_image {K : ∀ i, Subgroup (G i)} (hK : ∀ i, (ι i).range ≤ K i) (a : A) :
    j a ∈ p.image K := by
  obtain ⟨t, ht⟩ := p.exists_coefficients_eq a
  rw [← ht]
  exact p.projection_mem_image fun i => hK i ⟨t i, rfl⟩

theorem range_le_image {K : ∀ i, Subgroup (G i)} (hK : ∀ i, (ι i).range ≤ K i) :
    j.range ≤ p.image K := by
  rintro _ ⟨a, rfl⟩
  exact p.coefficient_mem_image hK a

include p in
/-- Central coefficients of the factors give central coefficients of the central product. -/
theorem range_le_center (hc : ∀ i, (ι i).range ≤ center (G i)) : j.range ≤ center E := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := p.exists_coefficients_eq a
  rw [← ht, Subgroup.mem_center_iff]
  intro g
  obtain ⟨x, rfl⟩ := p.surjective g
  rw [← map_mul, ← map_mul]
  congr 1
  funext i
  exact Subgroup.mem_center_iff.mp (hc i ⟨t i, rfl⟩) (x i)

/-- An element of the kernel of the projection that is trivial off the factor `i` is trivial,
when the coefficient maps are injective. -/
theorem eq_one_of_projection_eq_one (hι : ∀ i, Function.Injective (ι i)) {x : ∀ i, G i}
    (hx : p.projection x = 1) (i : Fin k) (hxi : ∀ l, l ≠ i → x l = 1) : x i = 1 := by
  obtain ⟨a, ha, rfl⟩ := p.kernel_coefficients x hx
  have hl : ∀ l, l ≠ i → a l = 1 := fun l hl => hι l ((hxi l hl).trans (map_one _).symm)
  rw [Fintype.prod_eq_single i hl] at ha
  change ι i (a i) = 1
  rw [ha, map_one]

include p in
/-- The coefficient map of the central product is injective when those of the factors are and
there is at least one factor. -/
theorem coefficient_injective (hι : ∀ i, Function.Injective (ι i)) (hk : 0 < k) :
    Function.Injective j := by
  rw [injective_iff_map_eq_one]
  intro a ha
  let i₀ : Fin k := ⟨0, hk⟩
  have h := p.project_coefficients (Pi.mulSingle i₀ a)
  rw [Fintype.prod_pi_mulSingle', ha] at h
  have h₀ := p.eq_one_of_projection_eq_one hι h i₀ fun l hl => by
    simp [Pi.mulSingle_eq_of_ne hl]
  simp only [Pi.mulSingle_eq_same] at h₀
  exact hι i₀ (h₀.trans (map_one _).symm)

theorem image_normal {K : ∀ i, Subgroup (G i)} (hK : ∀ i, (K i).Normal) :
    (p.image K).Normal where
  conj_mem n hn g := by
    obtain ⟨y, hy, rfl⟩ := hn
    obtain ⟨x, rfl⟩ := p.surjective g
    rw [← map_mul, ← map_inv, ← map_mul]
    exact p.projection_mem_image fun i => (hK i).conj_mem (y i) (hy i (Set.mem_univ i)) (x i)

theorem image_finiteIndex {K : ∀ i, Subgroup (G i)} (hK : ∀ i, (K i).FiniteIndex) :
    (p.image K).FiniteIndex := by
  have hpi : Subgroup.pi Set.univ K = ⨅ i, (K i).comap (Pi.evalMonoidHom G i) := by
    ext x
    simp [Subgroup.mem_pi, Subgroup.mem_iInf]
  have : (Subgroup.pi Set.univ K).FiniteIndex := by
    rw [hpi]
    exact Subgroup.finiteIndex_iInf fun i => by
      have := hK i
      infer_instance
  exact Subgroup.FiniteIndex.map_of_surjective _ p.surjective

/-- Commutators with the image of `∏ᵢ Nᵢ` are coefficients, when this holds in every factor. -/
theorem commutator_mem_range {N : ∀ i, Subgroup (G i)}
    (hN : ∀ i, ∀ g : G i, ∀ n ∈ N i, ⁅g, n⁆ ∈ (ι i).range) :
    ∀ g : E, ∀ n ∈ p.image N, ⁅g, n⁆ ∈ j.range := by
  intro g n hn
  obtain ⟨y, hy, rfl⟩ := hn
  obtain ⟨x, rfl⟩ := p.surjective g
  choose t ht using fun i => hN i (x i) (y i) (hy i (Set.mem_univ i))
  have hxy : ⁅x, y⁆ = fun i => ι i (t i) := funext fun i => (ht i).symm
  rw [← map_commutatorElement, hxy, p.project_coefficients]
  exact ⟨_, rfl⟩

theorem image_le_centralizer {H N : ∀ i, Subgroup (G i)}
    (h : ∀ i, N i ≤ centralizer (H i : Set (G i))) :
    p.image N ≤ centralizer (p.image H : Set E) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  funext i
  exact Subgroup.mem_centralizer_iff.mp (h i (hy i (Set.mem_univ i))) (x i) (hx i (Set.mem_univ i))

/-- The intersection of the images of `∏ᵢ Hᵢ` and `∏ᵢ Nᵢ` is the image of `∏ᵢ (Hᵢ ∩ Nᵢ)` when
every `Nᵢ` contains the coefficients. -/
theorem image_inf {H N : ∀ i, Subgroup (G i)} (hAN : ∀ i, (ι i).range ≤ N i) :
    p.image H ⊓ p.image N = p.image fun i => H i ⊓ N i := by
  apply le_antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have hk : y⁻¹ * x ∈ p.projection.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    obtain ⟨a, -, ha⟩ := p.kernel_coefficients _ hk
    refine p.projection_mem_image fun i => ⟨hx i (Set.mem_univ i), ?_⟩
    have hi : (y i)⁻¹ * x i = ι i (a i) := congrFun ha i
    rw [inv_mul_eq_iff_eq_mul.mp hi]
    exact (N i).mul_mem (hy i (Set.mem_univ i)) (hAN i ⟨a i, rfl⟩)
  · exact le_inf (p.image_mono fun i => inf_le_left) (p.image_mono fun i => inf_le_right)

/-- If each `(H i, N i)` is a special pair in `G i` relative to `(ι i).range` and each `ι i` is
injective, the centralizer of the intersection of the images is generated by the images. -/
theorem centralizer_inf_image {H N : ∀ i, Subgroup (G i)} (hι : ∀ i, Function.Injective (ι i))
    (hs : ∀ i, IsSpecialPair (ι i).range (H i) (N i)) :
    centralizer ((p.image H ⊓ p.image N : Subgroup E) : Set E) = p.image N ⊔ p.image H := by
  have hcent := p.image_le_centralizer fun i => (hs i).le_centralizer (A := (ι i).range)
  apply le_antisymm
  · intro g hg
    obtain ⟨x, rfl⟩ := p.surjective g
    have hxi : ∀ i, x i ∈ N i ⊔ H i := by
      intro i
      rw [← (hs i).centralizer_inf, Subgroup.mem_centralizer_iff]
      intro y hy
      have hmem : p.projection (Pi.mulSingle i y) ∈ p.image H ⊓ p.image N :=
        ⟨Subgroup.mem_map_of_mem _ ((Subgroup.mulSingle_mem_pi i y).mpr fun _ => hy.1),
          Subgroup.mem_map_of_mem _ ((Subgroup.mulSingle_mem_pi i y).mpr fun _ => hy.2)⟩
      have hc := Subgroup.mem_centralizer_iff.mp hg _ hmem
      have h1 : p.projection (Pi.mulSingle i y * x * (x * Pi.mulSingle i y)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_mul, map_mul, hc, mul_inv_cancel]
      have h2 := p.eq_one_of_projection_eq_one hι h1 i fun l hl => by
        simp [Pi.mulSingle_eq_of_ne hl]
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at h2
      exact mul_inv_eq_one.mp h2
    have hdec : ∀ i, ∃ n ∈ N i, ∃ h ∈ H i, n * h = x i := fun i => by
      have := (hs i).normal
      exact Subgroup.mem_sup_of_normal_right.mp (hxi i)
    choose n hn h hh hnh using hdec
    have hx : x = (fun i => n i) * fun i => h i := funext fun i => (hnh i).symm
    rw [hx, map_mul]
    exact Subgroup.mul_mem_sup (p.projection_mem_image hn) (p.projection_mem_image hh)
  · apply sup_le
    · intro m hm
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      exact Subgroup.mem_centralizer_iff.mp (hcent hm) z hz.1
    · intro m hm
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      exact (Subgroup.mem_centralizer_iff.mp (hcent hz.2) m hm).symm

/-- Special pairs in the factors, with injective coefficient maps, give a special pair in the
central product: the images of `∏ᵢ Hᵢ` and `∏ᵢ Nᵢ`, with kernel the range of `j`. -/
theorem isSpecialPair {H N : ∀ i, Subgroup (G i)} (hι : ∀ i, Function.Injective (ι i))
    (hs : ∀ i, IsSpecialPair (ι i).range (H i) (N i)) :
    IsSpecialPair j.range (p.image H) (p.image N) where
  le_left := p.range_le_image fun i => (hs i).le_left
  normal := p.image_normal fun i => (hs i).normal
  finiteIndex := p.image_finiteIndex fun i => (hs i).finiteIndex
  le_right := p.range_le_image fun i => (hs i).le_right
  commutator_mem := p.commutator_mem_range fun i => (hs i).commutator_mem
  le_centralizer := p.image_le_centralizer fun i => (hs i).le_centralizer
  centralizer_inf := p.centralizer_inf_image hι hs

end CentralProductPresentation

section BlockInternal

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ} (B : BlockShape r)
  (τ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)

/-- Multiply the coefficients and keep the tuple of block matrices: the map from the product of
the block extensions to the extension of the product cocycle `blockInternalCocycle`. -/
def blockInternalProductHom :
    (∀ i, (τ i).Extension) →* (blockInternalCocycle B τ).Extension where
  toFun x := ⟨∏ i, (x i).left, fun i => (x i).right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext (by simp) rfl
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (∏ i, (x i * y i).left) =
        (∏ i, (x i).left) * (∏ i, (y i).left) * ∏ i, τ i ((x i).right, (y i).right)
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => rfl
    · rfl

@[simp]
theorem blockInternalProductHom_left (x : ∀ i, (τ i).Extension) :
    (blockInternalProductHom B τ x).left = ∏ i, (x i).left := rfl

@[simp]
theorem blockInternalProductHom_right (x : ∀ i, (τ i).Extension) :
    (blockInternalProductHom B τ x).right = fun i => (x i).right := rfl

/-- The tuple placing all coefficients of `y` in the block `i₀` and the block matrices of `y` in
their blocks; its product is `y`. -/
def blockInternalLift (i₀ : Fin B.length) (y : (blockInternalCocycle B τ).Extension) :
    ∀ i, (τ i).Extension :=
  fun i => ⟨(Pi.mulSingle i₀ y.left : Fin B.length → A) i, y.right i⟩

theorem blockInternalProductHom_lift (i₀ : Fin B.length)
    (y : (blockInternalCocycle B τ).Extension) :
    blockInternalProductHom B τ (blockInternalLift B τ i₀ y) = y :=
  NormalizedTwoCocycle.Extension.ext (Fintype.prod_pi_mulSingle' i₀ y.left) rfl

/-- The product map is surjective when the block shape has at least one block. -/
theorem blockInternalProductHom_surjective (hB : 0 < B.length) :
    Function.Surjective (blockInternalProductHom B τ) :=
  fun y => ⟨blockInternalLift B τ ⟨0, hB⟩ y, blockInternalProductHom_lift B τ ⟨0, hB⟩ y⟩

/-- The extension of `blockInternalCocycle` as the central product of the block extensions: the
kernel of the product map consists of the coefficient tuples with product one. -/
def blockInternalCentralProductPresentation (hB : 0 < B.length) :
    CentralProductPresentation (fun i => inl (τ i)) (inl (blockInternalCocycle B τ)) where
  projection := blockInternalProductHom B τ
  surjective := blockInternalProductHom_surjective B τ hB
  project_coefficients _ := NormalizedTwoCocycle.Extension.ext rfl rfl
  kernel_coefficients x hx := by
    have hx' := MonoidHom.mem_ker.mp hx
    refine ⟨fun i => (x i).left, congrArg NormalizedTwoCocycle.Extension.left hx', ?_⟩
    funext i
    exact NormalizedTwoCocycle.Extension.ext rfl
      (congrFun (congrArg NormalizedTwoCocycle.Extension.right hx') i)

/-- For a block shape with at least one block, the image of the product of the full inverse
images of the `K i` is the full inverse image of `∏ᵢ K i`. -/
theorem blockInternal_image_comap (hB : 0 < B.length)
    (K : ∀ i, Subgroup (GeneralLinear (B.size i) F)) :
    (blockInternalCentralProductPresentation B τ hB).image (fun i => (K i).comap (projection (τ i))) =
      (Subgroup.pi Set.univ K).comap (projection (blockInternalCocycle B τ)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact fun i _ => hx i (Set.mem_univ i)
  · intro y hy
    rw [← blockInternalProductHom_lift B τ ⟨0, hB⟩ y]
    exact (blockInternalCentralProductPresentation B τ hB).projection_mem_image
      fun i => hy i (Set.mem_univ i)

/-- For a block shape with at least one block, special pairs of full inverse images in the block
extensions give a special pair of full inverse images in the extension of `blockInternalCocycle`. -/
theorem isSpecialPair_blockInternal (hB : 0 < B.length)
    {H N : ∀ i, Subgroup (GeneralLinear (B.size i) F)}
    (hs : ∀ i, IsSpecialPair (inl (τ i)).range ((H i).comap (projection (τ i)))
      ((N i).comap (projection (τ i)))) :
    IsSpecialPair (inl (blockInternalCocycle B τ)).range
      ((Subgroup.pi Set.univ H).comap (projection (blockInternalCocycle B τ)))
      ((Subgroup.pi Set.univ N).comap (projection (blockInternalCocycle B τ))) := by
  rw [← blockInternal_image_comap B τ hB H, ← blockInternal_image_comap B τ hB N]
  exact (blockInternalCentralProductPresentation B τ hB).isSpecialPair
    (fun i => NormalizedTwoCocycle.Extension.inl_injective (τ i)) hs

end BlockInternal

end Langlands.KazhdanPatterson
