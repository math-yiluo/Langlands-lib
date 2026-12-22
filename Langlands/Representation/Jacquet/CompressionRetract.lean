import Langlands.Representation.Jacquet.IwahoriContractionRemarks
import Langlands.Representation.Jacquet.CompressionStabilizationStatement
import Langlands.Representation.Jacquet.BlockCompressionProof

/-! # Descent of compression splittings along a homomorphism -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Jacquet
universe g h v w

section Retract
variable {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
  {T : Module.End ℂ X} {S : Module.End ℂ Y} {f : X →ₗ[ℂ] Y}

private theorem powers (hf : ∀ x, f (T x) = S (f x)) (n : ℕ) (x : X) :
    f ((T ^ n) x) = (S ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ' S, Module.End.mul_apply, hf, ih, Module.End.mul_apply]

private theorem kernels (hf : ∀ x, f (T x) = S (f x)) :
    (⨆ n : ℕ, LinearMap.ker (T ^ n)) ≤ (⨆ n : ℕ, LinearMap.ker (S ^ n)).comap f := by
  apply iSup_le
  intro n x hx
  change f x ∈ ⨆ n : ℕ, LinearMap.ker (S ^ n)
  apply le_iSup (fun n : ℕ => LinearMap.ker (S ^ n)) n
  rw [LinearMap.mem_ker, ← powers hf, LinearMap.mem_ker.mp hx, map_zero]

private theorem images (hf : ∀ x, f (T x) = S (f x)) {x : X}
    (hx : x ∈ ⨅ n : ℕ, LinearMap.range (T ^ n)) :
    f x ∈ ⨅ n : ℕ, LinearMap.range (S ^ n) := by
  rw [Submodule.mem_iInf] at hx ⊢
  intro n
  obtain ⟨y, hy⟩ := hx n
  exact ⟨f y, (powers hf n y).symm.trans (congrArg f hy)⟩

/-- The splitting by power kernels and stable image passes to an equivariant retract. -/
theorem splitting_of_retract (i : X →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] X) (h : Function.LeftInverse p i)
    (hi : ∀ x, i (T x) = S (i x)) (hp : ∀ y, p (S y) = T (p y))
    (hs : IsCompl (⨆ n : ℕ, LinearMap.ker (S ^ n)) (⨅ n : ℕ, LinearMap.range (S ^ n))) :
    IsCompl (⨆ n : ℕ, LinearMap.ker (T ^ n)) (⨅ n : ℕ, LinearMap.range (T ^ n)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    apply h.injective
    rw [map_zero]
    exact Submodule.disjoint_def.mp hs.disjoint (i x) (kernels hi hx) (images hi hx')
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
      ((eq_top_iff.mp (codisjoint_iff.mp hs.codisjoint)) (show i x ∈ (⊤ : Submodule ℂ Y) from Submodule.mem_top))
    exact Submodule.mem_sup.mpr ⟨p y, kernels hp hy, p z, images hp hz, by rw [← map_add, he, h x]⟩
end Retract

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
  (e : H →* G) (he : Continuous e) (L : OpenSubgroup H) (hL : IsCompact (L : Set H))
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hLK : ∀ l ∈ L, e l ∈ K)

/-- Forget some invariance by restricting to the smaller level. -/
def compressionSection (hLK : ∀ l ∈ L, e l ∈ K) :
    fixedVectors ρ K.toSubgroup →ₗ[ℂ] fixedVectors (ρ.comp e) L.toSubgroup :=
  (fixedVectors ρ K.toSubgroup).subtype.codRestrict _ fun x l => x.property ⟨_, hLK l l.property⟩

/-- Restore invariance by averaging at the larger level. -/
def compressionProjection :
    fixedVectors (ρ.comp e) L.toSubgroup →ₗ[ℂ] fixedVectors ρ K.toSubgroup :=
  ((Compact.averageMap ρ hρ K hK).comp (fixedVectors (ρ.comp e) L.toSubgroup).subtype).codRestrict
    _ fun x => Compact.averageMap_mem_fixedVectors ρ hρ K hK x.val

include hLK in
/-- If every level element is a product of a commuting element and an image
of the smaller level, splitting upstairs implies splitting downstairs. -/
theorem compactCompressionSplits_of_factor (a : H)
    (hf : ∀ k ∈ K, ∃ m ∈ K, Commute m (e a) ∧ ∃ l ∈ L, k = m * e l)
    (hs : CompactCompressionSplits (ρ.comp e) (isSmooth_comp e he hρ) L hL a) :
    CompactCompressionSplits ρ hρ K hK (e a) := by
  refine splitting_of_retract (T := compressedAction ρ hρ K hK (e a))
    (S := compressedAction (ρ.comp e) (isSmooth_comp e he hρ) L hL a)
    (compressionSection ρ e L K hLK) (compressionProjection ρ hρ e L K hK) ?_ ?_ ?_ hs
  · exact fun x => Subtype.ext (Compact.averageMap_id ρ hρ K hK x.val x.property)
  · intro x
    apply Subtype.ext
    change Compact.averageMap ρ hρ K hK (ρ (e a) x.val) =
      Compact.averageMap (ρ.comp e) (isSmooth_comp e he hρ) L hL (ρ (e a) x.val)
    apply Compact.orbitMean_eq_of_orbit_eq
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨m, hm, hc, l, hl, hk⟩ := hf k.val⁻¹ (K.inv_mem k.property)
      refine ⟨⟨l⁻¹, L.inv_mem hl⟩, ?_⟩
      have hx : ρ m⁻¹ x.val = x.val := x.property ⟨_, K.inv_mem hm⟩
      have hk' : k.val = e l⁻¹ * m⁻¹ := by rw [map_inv, ← mul_inv_rev, ← hk, inv_inv]
      change ρ (e l⁻¹) (ρ (e a) x.val) = ρ k.val (ρ (e a) x.val)
      rw [hk', map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρ m⁻¹), ← map_mul,
        hc.inv_left.eq, map_mul, Module.End.mul_apply (ρ (e a)), hx]
    · rintro ⟨l, rfl⟩
      exact ⟨⟨_, hLK l.val l.property⟩, rfl⟩
  · intro x
    apply Subtype.ext
    change Compact.averageMap ρ hρ K hK
      (Compact.averageMap (ρ.comp e) (isSmooth_comp e he hρ) L hL (ρ (e a) x.val)) =
      Compact.averageMap ρ hρ K hK (ρ (e a) (Compact.averageMap ρ hρ K hK x.val))
    trans Compact.averageMap ρ hρ K hK (ρ (e a) x.val)
    · exact map_averageMap_of_forall_eq (ρ.comp e) (isSmooth_comp e he hρ) L hL _ _ _ fun l =>
        averageMap_apply_of_mem ρ hρ K hK (hLK l l.property) _
    · symm
      apply averageMap_apply_averageMap
      intro k hk
      obtain ⟨m, hm, hc, l, hl, rfl⟩ := hf k hk
      refine ⟨m, hm, ?_⟩
      have hx : ρ (e l) x.val = x.val := x.property ⟨l, hl⟩
      rw [map_mul, Module.End.mul_apply, hx, ← Module.End.mul_apply, ← map_mul,
        hc.symm.eq, map_mul, Module.End.mul_apply]

/-- In an Iwahori factorization the radical factors already lift, so only
the middle factor can remain outside the image. -/
theorem compactCompressionSplits_of_iwahori_comap (a : H) {N M O : Subgroup G}
    (hN : N ≤ e.range) (hO : O ≤ e.range) (hMO : M ≤ Subgroup.normalizer (O : Set G))
    (hc : ∀ m ∈ M, m * e a = e a * m) (hI : IsIwahoriContraction K N M O (e a))
    (hL' : IsCompact (K.comap e he : Set H))
    (hs : CompactCompressionSplits (ρ.comp e) (isSmooth_comp e he hρ) (K.comap e he) hL' a) :
    CompactCompressionSplits ρ hρ K hK (e a) := by
  refine compactCompressionSplits_of_factor ρ hρ e he (K.comap e he) hL' K hK
    (fun _ h => h) a ?_ hs
  intro k hk
  obtain ⟨o, ho, m, hm, n, hn, rfl⟩ := hI.factor k hk
  refine ⟨m, hm.1, hc m hm.2, ?_⟩
  have hmem : m⁻¹ * (o * m * n) ∈ e.range := by
    rw [← mul_assoc, ← mul_assoc]
    exact e.range.mul_mem (hO ((Subgroup.mem_normalizer_iff''.mp (hMO hm.2) o).mp ho.2)) (hN hn.2)
  obtain ⟨l, hl⟩ := hmem
  refine ⟨l, ?_, by rw [hl, mul_inv_cancel_left]⟩
  change e l ∈ K
  rw [hl]
  exact K.mul_mem (K.inv_mem hm.1) hk

end Langlands.Jacquet
