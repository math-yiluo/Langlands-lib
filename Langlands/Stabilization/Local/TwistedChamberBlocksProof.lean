import Langlands.Stabilization.Local.TwistedChamberBlocks
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Stabilization.Local.SpectralChangeProof

/-! # Countably many fixed spaces and a common regular locus -/

noncomputable section
open Classical Filter
open scoped Topology
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {e : HeightImage M.α ≃+ Λ} {κ : Type} {B : Type}
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}

private theorem chamber_character (ind : TwistedInductionStatement.{0,0,0})
    {C : RationalChambers L e R a} {r : κ → V} (full : FullLattice Λ)
    (adm : AdmissibleCharacter X) (blocks : CofinalBlocks C r)
    {J : RationalFamily.{0} X M Λ} (hJ : C.IsWeightedFamily J) (τ : TemperedOmega.{0} M) :
    J τ ∈ blockCharacters X Λ r := by
  obtain ⟨R₀, P, W, hR, hP, hw, eq⟩ := hJ τ
  have polynomial : P.CompactPolynomial :=
    ((ind C.baseChart e τ adm full).2 R₀ hR).2 P hP |>.2.2.2.1
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (1 : rationalPoints X.G))
  choose N D S sub hD clear using fun n =>
    blocks τ (U n) (hU.mem_iff.mpr ⟨n, Set.Subset.rfl⟩)
  have large (f : C.Space τ) : ∀ᶠ n in atTop, f ∈ LinearMap.range (D n).incl := by
    let v := (R₀ 0).symm f
    obtain ⟨K, hK⟩ := (P.admissible 0).1 v
    have he : R₀ 0 v = f := (R₀ 0).apply_symm_apply f
    filter_upwards [hU.eventually_subset (K.isOpen.mem_nhds K.one_mem)] with n hn
    apply ((hD n).2.1.2 f).mpr
    intro x k
    have hk : P.ρ 0 k.val v = v := hK ⟨k.val, hn (sub n k.property)⟩
    have h := hP.1 0 k.val v x
    rw [hk, he] at h
    exact h.symm
  have covers : CoversFinite D := by
    intro Z hz
    obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hz)
    obtain ⟨n, hn⟩ := ((eventually_all_finite hs).mpr (fun f _ => large f)).exists
    exact ⟨n, Submodule.span_le.mpr (fun f hf => hn f hf)⟩
  have hW : HasBlockWeights D W := fun t n x => hw (N n) (D n) (S n) (hD n) t x
  have compatible : CompatibleBlocks D (⋂ n, S n) := by
    constructor
    · intro x y
      exact ((large x).and (large y)).exists
    · intro t _ i j x y hxy
      rw [← hW t i, ← hW t j, hxy]
  have : CompactSpace (RealTorus Λ) := (spectralMeasure Λ full).1
  have : T2Space (RealTorus Λ) := (spectralMeasure Λ full).2.1
  have dense : Dense (⋂ n, S n) :=
    dense_iInter_of_isOpen (fun n => (hD n).2.2.1) (fun n => (hD n).2.2.2.1)
  have good (n : ℕ) : (D n).Regular R (⋂ m, S m) := by
    obtain ⟨_, _, _, _, _, _, _, reg⟩ := hD n
    exact ⟨reg.1, fun s hs => reg.2 s (Set.mem_iInter.mp hs n)⟩
  let T : TraceBlocks X Λ r :=
    { E := C.Space τ
      action := P
      polynomial := polynomial
      B := B
      Φ := R
      a := a
      roots := C.A.roots
      levi := C.A.flat
      I := ℕ
      block := D
      covers := covers
      locus := ⋂ n, S n
      dense := dense
      good := good
      compatible := compatible
      poles := clear }
  refine ⟨T, ?_⟩
  intro W' hw'
  have he : W = W' := by
    funext t
    apply LinearMap.ext
    intro x
    obtain ⟨i, v, rfl⟩ := (large x).exists
    exact (hW t i v).trans (hw' t i v).symm
  subst W'
  exact eq

theorem twistedChamberBlocks : TwistedChamberBlocksStatement.{w} := by
  intro ind F _ _ _ _ _ M N _ _ G L D S H Y l κ r h
  have one (g : N) (hg : l < g) (τ : TemperedOmega.{0} (G l)) :
      Y.J l g hg τ ∈ blockCharacters (G g) (Weighted.heightLattice (Y.frame l).n) r := by
    obtain ⟨B, _, _, _, R, a, C, hC, hJ⟩ := h g hg
    exact chamber_character ind (Y.full l) (Y.admissible g) hC hJ τ
  refine ⟨one, ?_⟩
  intro g hg τ d hd
  let e := (Y.frame l).e
  obtain ⟨d₀, _, unique, _⟩ := spectralChange (e.symm.trans e) (Y.full l) (Y.full l)
  have hid : DualProjection (e.symm.trans e).toAddMonoidHom (AddMonoidHom.id _) := by
    intro x t
    change phase x t = phase (e (e.symm x)) t
    rw [e.apply_symm_apply]
  have he := (unique d hd).trans (unique _ hid).symm
  rw [he]
  exact Submodule.subset_span (one g hg τ)

end Langlands.Stabilization.Local.Twisted
