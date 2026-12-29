import Langlands.Stabilization.Local.TwistedSpectralMaps
import Langlands.Stabilization.Local.TwistedInvariantProof

/-! # Recovering ordinary conjugation from the weighted coefficients -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Weighted.LeviSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

namespace CharacterTower
variable (A : CharacterTower H)

private theorem entry [CharZero F] (support : SpectralSupportLaws) (phi : SpectralPhiLaws)
    (hs : HeightSupportStatement.{0,0,0,0,0,0})
    (pw : PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0})
    (wc : WeightedCharacterPhiStatement.{0,0,0,0,0,0})
    (coord : HeightCoordinatesStatement.{0,0,0,0,0,0}) (l g : N) (h : l < g) :
    ∃ T : (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q,
      (∀ f q, (∀ i y, A.slice l i y q = A.coeff l g h i y f) ↔ q = T f) ∧
      (chart (G l)).UniformAlmostLevel (chart (G g)) T ∧
      (chart (G l)).AlmostHeight (chart (G g)) (H.project l g) T := by
  obtain ⟨hr, hf, hp, hd, he⟩ := A.inputs l g h
  obtain ⟨_, ⟨d, hc, hv⟩, ht, hw⟩ :=
    support (G g) (G l) (A.inc l g h) (A.model l g h) (A.frame g)
  obtain ⟨hsup, _, hm⟩ := ht (A.π l g h) (A.traces l g h)
  obtain ⟨T, hT, hlev, hcut⟩ := ((phi (G g)).2 pw wc coord).1 (G l)
    (A.inc l g h) (A.model l g h) ⟨hr, hf, hp, hd, hsup, hw hs d hv hr (he d hc hv)⟩
  rw [A.project l g h]
  refine ⟨T, ?_, hlev, hcut⟩
  intro f q
  rw [← hT, hm]
  constructor
  · intro e j y
    obtain ⟨i, rfl⟩ := A.onto l g h j
    rw [A.agree]
    exact e i y
  · intro e i y
    have hh := e (A.index l g h i) y
    rw [A.agree] at hh
    exact hh

private theorem assemble
    (φ : ∀ l g, (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q)
    (off : ∀ l g, ¬ l ≤ g → φ l g = 0)
    (diag : ∀ l f, φ l l f = (sourceChart (G l)).ofCompact ((G l).tests.classOf f))
    (rep : ∀ l g (h : l < g) f q, (∀ i y, A.slice l i y q = A.coeff l g h i y f) ↔ q = φ l g f)
    (conj : A.Conjugates) (l : N) : S.Conjugation (φ l) H.δ H.q := by
  intro g a f
  refine ⟨?_, (H.conjugation g a f).2⟩
  by_cases h : l < g
  · symm
    apply (rep l g h _ _).mp
    intro i y
    rw [conj.2 l g h a f i y]
    let J := Finset.univ.filter (· < g)
    let u (k : N) := A.slice l i y (φ l k (H.q g a k f))
    have eq : (∑ k ∈ J, u k) = u l +
        ∑ k ∈ J, if hk : l < k then A.coeff l k hk i y (H.q g a k f) else 0 := by
      have one : u l = ∑ k ∈ J, if l = k then u l else 0 := by
        simp [J, h]
      rw [one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases e : l = k
      · subst k
        simp
      rw [ite_eq_right e, zero_add]
      by_cases hk : l < k
      · rw [dite_eq_left hk]
        exact (rep l k hk _ _).mpr rfl i y
      rw [dite_eq_right hk]
      simp [u, off l k (fun le => hk (lt_of_le_of_ne le e)), slice, Schwartz.classCoefficient]
      exact map_zero (A.trace l i)
    have hl : u l = A.slice l i y
        ((sourceChart (G l)).ofCompact ((G l).tests.classOf (H.q g a l f))) := by
      unfold u
      rw [diag]
    rw [← hl, ← eq]
    simp only [u, J, slice, Schwartz.classCoefficient, map_sum]
    exact map_sum (A.trace l i) (fun k => (sourceChart (G l)).component y
      (φ l k (H.q g a k f))) J
  · have hz : φ l g (H.δ g a f) = 0 := by
      by_cases e : l = g
      · subst l
        rw [diag, conj.1]
        exact map_zero (sourceChart (G g)).ofCompact
      rw [off l g (fun le => h (lt_of_le_of_ne le e)), LinearMap.zero_apply]
    rw [hz]
    symm
    exact Finset.sum_eq_zero fun k hk => by
      rw [off l k (fun le => h (lt_of_le_of_lt le (Finset.mem_filter.mp hk).2)),
        LinearMap.zero_apply]

end CharacterTower

theorem twistedSpectralMaps : TwistedSpectralMapsStatement.{w} := by
  intro support phi hs pw wc coord F _ _ _ _ _ M N _ _ G L D S H A conj
  choose T hT hlev hcut using A.entry support phi hs pw wc coord
  let φ (l g : N) : (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q :=
    if h : l < g then T l g h else (sourceChart (G l)).ofCompact.comp (S.cφ l g)
  have off (l g : N) (h : ¬ l ≤ g) : φ l g = 0 := by
    have hn : ¬ l < g := fun lt => h lt.le
    simp only [φ, dite_eq_right hn, S.off l g h]
    exact LinearMap.ext fun _ => map_zero (sourceChart (G l)).ofCompact
  have diag (l : N) (f) : φ l l f = (sourceChart (G l)).ofCompact ((G l).tests.classOf f) := by
    simp only [φ, dite_eq_right (lt_irrefl l), S.diag]
    rfl
  have rep (l g : N) (h : l < g) (f q) :
      (∀ i y, A.slice l i y q = A.coeff l g h i y f) ↔ q = φ l g f := by
    simpa only [φ, dite_eq_left h] using hT l g h f q
  let O : OrdinaryMaps H := ⟨φ, off, diag, A.assemble φ off diag rep conj,
    fun l g h => by simpa only [φ, dite_eq_left h] using hcut l g h⟩
  refine ⟨O, fun l g h f => (rep l g h _ _).mpr rfl, ?_, ?_, ?_⟩
  · intro O' ho
    funext l g
    by_cases he : l = g
    · subst g
      exact LinearMap.ext fun f => (O'.diagonal l f).trans (O.diagonal l f).symm
    by_cases le : l ≤ g
    · have h := lt_of_le_of_ne le he
      exact LinearMap.ext fun f => (rep l g h _ _).mp (ho l g h f)
    rw [O'.off l g le, O.off l g le]
  · intro l g h
    simpa only [O, φ, dite_eq_left h] using hlev l g h
  · intro P hp
    obtain ⟨I, hi, hu, _, _, link⟩ := twistedInvariant P hp O
    exact ⟨I, hi, hu, link⟩

end Langlands.Stabilization.Local.Twisted
