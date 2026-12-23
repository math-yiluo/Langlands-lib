import Langlands.Endoscopy.GenericIntertwining.ArchimedeanImaginaryIdentity
import Langlands.Representation.RealReductive.VoganRootArrangement

/-! # Cancellation in a gallery of smooth intertwining operators -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open Set
open scoped Manifold _root_.Topology

universe u v b w r d

variable {W : Type w} [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W} {ι : Type r}

namespace Langlands.RealReductive.RootArrangement

/-- Labels of chambers. Distinct labels can carry the same positive system. -/
structure Labeling (Φ : RootArrangement W) (ι : Type r) where
  pos : ι → Set W
  chamber : ∀ i, Φ.Chamber (pos i)
  neighbor : ∀ i, ∀ a ∈ pos i, Wall (pos i) a → ∃ j, pos j = cross (pos i) a

namespace Labeling

variable (C : Φ.Labeling ι)

/-- No root positive at both ends changes sign at the middle label. -/
def Between (i j k : ι) : Prop := C.pos i ∩ C.pos k ⊆ C.pos j

def Adjacent (i j : ι) : Prop :=
  ∃ a ∈ C.pos i, Wall (C.pos i) a ∧ C.pos j = cross (C.pos i) a

/-- A reduced gallery from the middle label to the last suffices. At
each step one either appends a crossing or undoes a preceding crossing. -/
theorem comp {E : ι → Type d} (T : ∀ i j, E i → E j)
    (hadd : ∀ i j k, C.Between i j k → ∀ x, T j k (T i j x) = T i k x)
    (hinv : ∀ i j, C.Adjacent i j → ∀ x, T i j (T j i x) = x)
    (i j k : ι) (x : E i) : T j k (T i j x) = T i k x := by
  let P := fun U : Set W => ∃ l, C.pos l = U ∧ T j l (T i j x) = T i l x
  have init : P (C.pos j) := ⟨j, rfl, hadd i j j inter_subset_right x⟩
  have step : ∀ U, Φ.Chamber U → C.pos j ∩ C.pos k ⊆ U → U ⊆ C.pos j ∪ C.pos k →
      ∀ a ∈ C.pos j, a ∉ C.pos k → a ∈ U → Wall U a → P U → P (cross U a) := by
    rintro _ _ _ _ a haj _ ha hw ⟨l, rfl, hl⟩
    obtain ⟨m, hm⟩ := C.neighbor l a ha hw
    have hb (s : ι) (has : a ∈ C.pos s) : C.Between s l m := by
      rintro b ⟨hb, hbm⟩
      rw [hm] at hbm
      rcases hbm with rfl | hbl
      · exact False.elim (((C.chamber s).neg_mem ((C.chamber s).subset has)).mp hb has)
      · exact hbl.1
    refine ⟨m, hm, ?_⟩
    rw [← hadd j l m (hb j haj), hl]
    by_cases hai : a ∈ C.pos i
    · exact hadd i l m (hb i hai) x
    · have hback : C.Between i m l := by
        rintro b ⟨hbi, hbl⟩
        rw [hm]
        exact Or.inr ⟨hbl, fun e => hai ((show b = a from e) ▸ hbi)⟩
      rw [← hadd i m l hback]
      exact hinv l m ⟨a, ha, hw, hm⟩ _
  obtain ⟨l, hl, he⟩ := (C.chamber j).gallery (C.chamber k) P init step
  have hb (s : ι) : C.Between s l k := by
    unfold Between
    rw [hl]
    exact inter_subset_right
  rw [← hadd j l k (hb j), he, hadd i l k (hb i)]

end Labeling
end Langlands.RealReductive.RootArrangement

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {P : ι → ParabolicPair R}
  {σ : ∀ i, HilbertRepresentation.{v,b} (P i).zeroLeviSubgroup}
  {p : ∀ i, S.ComplexDual → (P i).ComplexDual}

/-- Families between fixed inducing data at each label, with parameters
pulled back to a common split dual. Each ordered pair has its own domain. -/
structure RegularSystem (P : ι → ParabolicPair R)
    (σ : ∀ i, HilbertRepresentation.{v,b} (P i).zeroLeviSubgroup)
    (p : ∀ i, S.ComplexDual → (P i).ComplexDual) where
  op : ∀ i j t, (Ind (P i) (σ i) (p i t)).IntertwiningMap (Ind (P j) (σ j) (p j t))
  domain : ι → ι → Set S.ComplexDual
  imaginary : ∀ i j t, (∀ X, (t X).re = 0) → t ∈ domain i j
  mero : ∀ i j, Tested (p i 0) (p j 0) (op i j)
    (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f (domain i j))
  continuous : ∀ i j t, t ∈ domain i j →
    Continuous[(P i).smoothInductionTopology (σ i) (p i t),
      (P j).smoothInductionTopology (σ j) (p j t)] (op i j t)

namespace RegularSystem

variable (A : RegularSystem P σ p) (C : Φ.Labeling ι)

theorem zero_mem (i j : ι) : 0 ∈ A.domain i j := A.imaginary i j 0 (fun _ => rfl)

private theorem eq_id (i : ι) (hσ : (σ i).IsUnitary)
    {D : ∀ s, (Ind (P i) (σ i) (p i s)).IntertwiningMap (Ind (P i) (σ i) (p i s))}
    {U : Set S.ComplexDual}
    (hm : Tested (p i 0) (p i 0) D (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U))
    (h₀ : 0 ∈ U) (he : ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) →
      D t = Representation.IntertwiningMap.id _)
    {t : S.ComplexDual} (ht : t ∈ U)
    (hc : Continuous[(P i).smoothInductionTopology (σ i) (p i t),
      (P i).smoothInductionTopology (σ i) (p i t)] (D t)) :
    D t = Representation.IntertwiningMap.id _ := by
  let B := fun s => Representation.IntertwiningMap.id (Ind (P i) (σ i) (p i s))
  have hb : Tested (p i 0) (p i 0) B
      (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f univ) := by
    intro F _ L
    have heq : pictureCoefficient (p i 0) (p i 0) B F L =
        fun _ : S.ComplexDual => L ((P i).normalizedInductionEmbed (σ i) (p i 0) F) := by
      funext s
      simp only [pictureCoefficient, B, inPicture_apply, Representation.IntertwiningMap.id_apply,
        flatTransport_trans, flatTransport_self]
    rw [heq]
    exact isMeromorphicOn_const (E := S.ComplexDual) _
  let : TopologicalSpace ↥((P i).normalizedInductionSmooth (σ i) (p i t)) :=
    (P i).smoothInductionTopology (σ i) (p i t)
  exact hm.eq_of_imaginary hb ⟨h₀, mem_univ _⟩ (fun s _ => he s)
    hσ ⟨ht, mem_univ _⟩ hc continuous_id

theorem identity (i : ι) (hσ : (σ i).IsUnitary)
    (he : ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) →
      A.op i i t = Representation.IntertwiningMap.id _)
    {t : S.ComplexDual} (ht : t ∈ A.domain i i) :
    A.op i i t = Representation.IntertwiningMap.id _ :=
  eq_id i hσ (A.mero i i) (A.zero_mem i i) he ht (A.continuous i i t ht)

variable
    (hadd : ∀ i j k, C.Between i j k → ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) →
      (A.op j k t).comp (A.op i j t) = A.op i k t)
    (hinv : ∀ i j, C.Adjacent i j → ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) →
      ∀ F, A.op i j t (A.op j i t F) = F)

include hadd hinv

theorem product_imaginary (i j k : ι) (s : S.ComplexDual) (hs : ∀ X, (s X).re = 0) :
    (A.op j k s).comp (A.op i j s) = A.op i k s := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  refine C.comp (E := fun l => ↥((P l).normalizedInductionSmooth (σ l) (p l s)))
    (fun l m => A.op l m s) ?_ (fun l m h => hinv l m h s hs) i j k F
  intro l m n h D
  exact DFunLike.congr_fun (hadd l m n h s hs) D

/-- Only the length-additive and adjacent inverse laws on imaginary
twists enter the proof. The final domain involves just three families. -/
theorem product
    (i j k : ι) (hσ : (σ i).IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (σ j).action (P j).zeroLevi.maximalCompact)
    {t : S.ComplexDual} (hij : t ∈ A.domain i j) (hjk : t ∈ A.domain j k)
    (hik : t ∈ A.domain i k) : (A.op j k t).comp (A.op i j t) = A.op i k t := by
  let top (l : ι) : TopologicalSpace ↥((P l).normalizedInductionSmooth (σ l) (p l t)) :=
    (P l).smoothInductionTopology (σ l) (p l t)
  exact ((A.mero j k).comp_meromorphic (A.mero i j) ha).eq_of_imaginary (A.mero i k)
    ⟨⟨A.zero_mem i j, A.zero_mem j k⟩, A.zero_mem i k⟩
    (fun s _ => A.product_imaginary C hadd hinv i j k s) hσ
    ⟨⟨hij, hjk⟩, hik⟩ ((A.continuous j k t hjk).comp (A.continuous i j t hij))
    (A.continuous i k t hik)

/-- The inverse formula does not require the diagonal family to be
regular at the parameter in question. -/
theorem inverse (i j : ι) (hσ : (σ i).IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (σ j).action (P j).zeroLevi.maximalCompact)
    (he : ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) →
      A.op i i t = Representation.IntertwiningMap.id _)
    {t : S.ComplexDual} (hij : t ∈ A.domain i j) (hji : t ∈ A.domain j i) :
    (A.op j i t).comp (A.op i j t) = Representation.IntertwiningMap.id _ := by
  let top (l : ι) : TopologicalSpace ↥((P l).normalizedInductionSmooth (σ l) (p l t)) :=
    (P l).smoothInductionTopology (σ l) (p l t)
  exact eq_id i hσ ((A.mero j i).comp_meromorphic (A.mero i j) ha)
    ⟨A.zero_mem i j, A.zero_mem j i⟩
    (fun s hs => (A.product_imaginary C hadd hinv i j i s hs).trans (he s hs))
    ⟨hij, hji⟩ ((A.continuous j i t hji).comp (A.continuous i j t hij))

end RegularSystem
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
