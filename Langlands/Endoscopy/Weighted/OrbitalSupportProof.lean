import Langlands.Endoscopy.Weighted.OrbitalSupport
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof

/-! # Support of local orbital duals on fibers of the class map -/

noncomputable section
open Filter Topology MulAction Set
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v s

section

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

/-- The sum of the local duals over a finite set of classes is the annihilator of the
intersection of the local vanishing subspaces. -/
theorem iSup_geometricAt {S : Set Y} (hS : S.Finite) :
    (⨆ c ∈ S, geometricAt A (classFilter p c)) =
      (⨅ c ∈ S, vanishing A (classFilter p c)).dualAnnihilator := by
  have : Finite S := hS.to_subtype
  rw [← iSup_subtype'', ← iInf_subtype'', Subspace.dualAnnihilator_iInf_eq]
  rfl

end

namespace OrbitalSpace

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  (P : OrbitalSpace A p)

/-- A test vanishing on the fiber over `c` has image zero near `c`: the image of its
compact support is closed and misses `c`. -/
theorem test_mem_vanishing [T2Space Y] {c : Y} {f : SchwartzBruhat P.X}
    (hf : ∀ x, P.π x = c → f x = 0) : P.test f ∈ vanishing A (classFilter p c) := by
  have hK : IsClosed (P.π '' Function.support f) :=
    ((Hecke.TestFunction.isCompact_support f).image P.cont).isClosed
  have hc : c ∉ P.π '' Function.support f := by
    rintro ⟨x, hx, rfl⟩
    exact hx (hf x rfl)
  change ∀ᶠ i in classFilter p c, A.eval i (P.test f) = 0
  filter_upwards [preimage_mem_comap (m := p) (hK.isOpen_compl.mem_nhds hc)] with i hi
  apply P.fiber i f
  intro x hx
  by_contra hne
  exact hi ⟨x, hne, hx⟩

/-- An element of the quotient that vanishes near finitely many classes is the image
of a test vanishing on their fibers. Cut a preimage down to the inverse image of a
clopen neighborhood of the classes inside the vanishing region and subtract. -/
theorem exists_test_of_mem_iInf [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {S : Set Y} (hS : S.Finite) {q : A.Q}
    (hq : q ∈ ⨅ c ∈ S, vanishing A (classFilter p c)) :
    ∃ f : SchwartzBruhat P.X, (∀ x, P.π x ∈ S → f x = 0) ∧ P.test f = q := by
  obtain ⟨f, rfl⟩ := P.onto q
  have hloc : ∀ c ∈ S, ∃ V : Set Y, IsClopen V ∧ c ∈ V ∧
      ∀ i, p i ∈ V → A.eval i (P.test f) = 0 := by
    intro c hc
    have h : P.test f ∈ vanishing A (classFilter p c) :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hq c) hc
    obtain ⟨U, hU, hsub⟩ := mem_comap.mp h
    obtain ⟨V, hV, hcV, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hU
    exact ⟨V, hV, hcV, fun i hi => hsub (hVU hi)⟩
  choose! V hV hcV hVz using hloc
  have hW : IsClopen (⋃ c ∈ S, V c) := hS.isClopen_biUnion hV
  let g := Whittaker.BruhatCompatibleSupport.clopenCutoff (hW.preimage P.cont) f
  have hg : ∀ x, P.π x ∈ ⋃ c ∈ S, V c → g x = f x := fun x hx =>
    Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem _ f hx
  refine ⟨f - g, ?_, ?_⟩
  · intro x hx
    have hx' : P.π x ∈ ⋃ c ∈ S, V c := mem_biUnion hx (hcV _ hx)
    change f x - g x = 0
    rw [hg x hx', sub_self]
  · rw [map_sub, sub_eq_self]
    apply (orbitalQuotient A).2
    intro i
    rw [map_zero]
    by_cases hi : p i ∈ ⋃ c ∈ S, V c
    · obtain ⟨c, hc, hiV⟩ := mem_iUnion₂.mp hi
      have he : A.eval i (P.test g) = A.eval i (P.test f) := by
        have h0 := P.fiber i (g - f) (fun x hx => by
          change g x - f x = 0
          rw [hg x (hx ▸ hi), sub_self])
        rwa [map_sub, map_sub, sub_eq_zero] at h0
      rw [he, hVz c hc i hiV]
    · exact P.fiber i g (fun x hx =>
        Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_notMem _ f
          (show P.π x ∉ ⋃ c ∈ S, V c from hx ▸ hi))

/-- The support description of the sum of local duals over finitely many classes. -/
theorem fiberSupport [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {S : Set Y} (hS : S.Finite) (τ : Dist A) :
    τ ∈ (⨆ c ∈ S, geometricAt A (classFilter p c)) ↔
      τ.comp P.test ∈ Distribution.supportedOn (P.π ⁻¹' S) := by
  rw [iSup_geometricAt hS, Submodule.mem_dualAnnihilator, mem_supportedOn_iff]
  constructor
  · intro h f hf
    apply h
    rw [Submodule.mem_iInf]
    intro c
    rw [Submodule.mem_iInf]
    intro hc
    exact P.test_mem_vanishing (fun x hx => hf x (by rw [mem_preimage, hx]; exact hc))
  · intro h q hq
    obtain ⟨f, hf, rfl⟩ := P.exists_test_of_mem_iInf hS hq
    exact h f hf

/-- Given finite detecting families, the local quotient at `c` is spanned by the images
of the detecting tests, so its dimension is at most the number of orbits over `c`. -/
theorem fiberDimension [T2Space Y]
    (hT : FiniteOrbitCharacterTestsStatement.{u,u}) (c : Y) :
    FiniteDimensional ℂ (LocalTests A (classFilter p c)) ∧
      Module.finrank ℂ (LocalTests A (classFilter p c)) ≤
        (Quotient.mk (orbitRel P.G P.X) '' (P.π ⁻¹' {c})).ncard := by
  classical
  have hZ : IsClosed (P.π ⁻¹' {c}) := isClosed_singleton.preimage P.cont
  have hinv : ∀ (g : P.G) (x : P.X), x ∈ P.π ⁻¹' {c} → g • x ∈ P.π ⁻¹' {c} := by
    intro g x hx
    rw [mem_preimage, P.invariant]
    exact hx
  obtain ⟨s, hcard, hsep⟩ := hT P.G P.X P.ω P.smooth _ hZ hinv (P.finite c)
  set L := classFilter p c
  let v : SchwartzBruhat P.X → LocalTests A L := fun f => (vanishing A L).mkQ (P.test f)
  have hspan : Submodule.span ℂ ((s.image v : Finset (LocalTests A L)) : Set (LocalTests A L)) =
      ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro l hl
    rw [Submodule.mem_dualAnnihilator] at hl
    let D : Distribution P.X := (l.comp (vanishing A L).mkQ).comp P.test
    have hD : D = 0 := by
      apply hsep D
      · intro f hf
        have h0 : (vanishing A L).mkQ (P.test f) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (P.test_mem_vanishing (fun x hx => hf x hx))
        change l ((vanishing A L).mkQ (P.test f)) = 0
        rw [h0, map_zero]
      · intro g
        ext f
        change l ((vanishing A L).mkQ (P.test (Hecke.TestFunction.pullback
          (Homeomorph.smul g) f))) = (P.ω g : ℂ) • l ((vanishing A L).mkQ (P.test f))
        rw [P.transforms, map_smul, map_smul]
      · intro f hf
        exact hl (v f) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hf)))
    rw [Submodule.mem_bot]
    refine LinearMap.ext fun w => ?_
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨f, rfl⟩ := P.onto q
    exact LinearMap.congr_fun hD f
  have hfin : Module.Finite ℂ (LocalTests A L) := ⟨⟨s.image v, hspan⟩⟩
  refine ⟨hfin, ?_⟩
  calc Module.finrank ℂ (LocalTests A L)
      = Module.finrank ℂ (⊤ : Submodule ℂ (LocalTests A L)) := (finrank_top ℂ _).symm
    _ = Module.finrank ℂ (Submodule.span ℂ
          ((s.image v : Finset (LocalTests A L)) : Set (LocalTests A L))) := by rw [hspan]
    _ ≤ (s.image v).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le
    _ ≤ _ := hcard

/-- Membership in the sum of all local duals is support on finitely many orbits. -/
theorem finiteOrbitSupport [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (τ : Dist A) : τ ∈ geometric A (classFilter p) ↔ P.OnFiniteOrbits τ := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS⟩ := Submodule.mem_iSup_iff_exists_finset.mp h
    have hsupp := (P.fiberSupport S.finite_toSet τ).mp hS
    let reps : Finset P.X :=
      S.biUnion fun c => (P.finite c).toFinset.image Quotient.out
    refine ⟨reps, supportedOn_mono ?_ hsupp⟩
    intro x hx
    rw [mem_iUnion₂]
    refine ⟨Quotient.out (Quotient.mk (orbitRel P.G P.X) x), ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      refine ⟨P.π x, hx, Finset.mem_image.mpr ⟨Quotient.mk (orbitRel P.G P.X) x, ?_, rfl⟩⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨x, rfl, rfl⟩
    · exact mem_orbit_symm.mp (Quotient.mk_out (s := orbitRel P.G P.X) x)
  · rintro ⟨s, hs⟩
    have hsub : (⋃ x ∈ s, orbit P.G x) ⊆ P.π ⁻¹' ((s.image P.π : Finset Y) : Set Y) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hxy
      rw [mem_preimage, P.invariant, Finset.mem_coe]
      exact Finset.mem_image_of_mem _ hy
    have h := (P.fiberSupport (s.image P.π).finite_toSet τ).mpr (supportedOn_mono hsub hs)
    exact (iSup₂_le fun c _ => le_iSup (fun c => geometricAt A (classFilter p c)) c) h

end OrbitalSpace

/-- The support and orbit-count assertions, given finite detecting families for
character-equivariant distributions supported on finitely many orbits. -/
theorem orbitalSupport_of_tests (hT : FiniteOrbitCharacterTestsStatement.{u,u}) :
    OrbitalSupportStatement.{u,v,s} :=
  ⟨fun _ _ _ _ _ _ _ P _ hS τ => P.fiberSupport hS τ,
    fun _ _ _ _ _ _ _ P c => P.fiberDimension hT c,
    fun _ _ _ _ _ _ _ P τ => P.finiteOrbitSupport τ⟩

/-- Support on fibers, the orbit bound for the local quotients and support on
finitely many orbits. -/
theorem orbitalSupport : OrbitalSupportStatement.{u,v,s} :=
  orbitalSupport_of_tests finiteOrbitCharacterTests.{u,u}

end Langlands.Endoscopy.Weighted.OrbitalGerm
