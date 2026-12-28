import Langlands.Stabilization.Geometric.AdmissibleReplacementProof
import Langlands.Stabilization.Geometric.EllipticRationalityProof
import Langlands.Stabilization.Geometric.HeckeGeometricCriteria
import Langlands.Stabilization.Geometric.LocalizationProof
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof
import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # Admissible parts at a fixed level in the simultaneous recursion -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange GlobalCentralTorus.UnramifiedProduct GeometricTests

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

open scoped CategoryTheory.MonObj in
/-- The support of an admissible test can meet only allowed semisimple parts. -/
theorem DistributionBasis.allowed_of_eval (D : DistributionBasis ζ S T)
    {p : ζ.Part S} (d : D.U p) {f : T.space} (hf : f ∈ T.adm) (hd : d.val f ≠ 0) :
    elliptic.allowed p := by
  have hm := mt ((localization D).1 p d f) hd
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hm
  obtain ⟨s, hs, hsy⟩ := hy'
  obtain ⟨j, t, he, _⟩ := s.property
  have hn : s.val.Nonempty := by rw [he]; exact ⟨_, 1, 1, rfl⟩
  obtain ⟨x, hx⟩ := hn
  change G.AdmissibleSet S (ζ.locus S p)
  change G.AdmissibleSet S (T.support f) at hf
  apply Admissible.mono hf
  rintro _ ⟨z, hz, rfl⟩
  have hw := ζ.weylConstant S p s hs x hx
  exact ⟨y, hy, (hw y ⟨s, hs, hsy⟩).symm.trans (hw z hz)⟩

/-- A single nonzero distribution on a global allowed part has an admissible
test detecting it. No stability condition is imposed on the test. -/
theorem DistributionBasis.detect_global (D : DistributionBasis ζ S T)
    (ht : T.IsHecke) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    {p : ζ.Part S} (hg : ζ.GlobalPart S p) (ha : elliptic.allowed p)
    (d : D.U p) (hd : d ≠ 0) : ∃ f ∈ T.adm, d.val f ≠ 0 := by
  obtain ⟨a, he⟩ := hg.weylTuple_image
  have hr : ζ.RationalAdmissible S p := by
    change Admissible F S (G.weylTuple S '' ζ.locus S p) at ha
    rw [he] at ha
    refine ⟨a, ha, fun y hy => Set.mem_singleton_iff.mp ?_⟩
    rw [← he]
    exact Set.mem_image_of_mem _ hy
  have hc : T.CompactModTorus ∧ T.StableCutoffs ⟨Sum.inr q,hq⟩ := by
    obtain ⟨K,hK⟩ := ht
    rw [hK]
    exact ⟨hecke_compactModTorus _ _ _ _ _, hecke_stableCutoffs _ _ _ _ _ _ _⟩
  have hw := UnipotentLocalization.weylCutoffs_of_stableCutoffs weylGeometry weylConstancy _ hc.2
  -- Forget the kernel condition in the replacement theorem.
  let E : DistributionBasis ζ S T := { D with stablyNull := ⊤ }
  have hk : E.StableFibreKernels ⟨Sum.inr q,hq⟩ :=
    ⟨∅, by simp, by simp [E]⟩
  have hl : T.LocallyFinite {p} := fun _ _ => (Set.finite_singleton p).subset (fun _ h => h.1)
  have hrepl := (admissibleReplacement F G Z ζ S q hq (Z.weylRegularity S)).1
    T E hc.1 hw hk {p} hl (by simpa using hr)
  have hn : ∃ f, d.val f ≠ 0 := by
    by_contra! hz
    exact hd (Subtype.ext (LinearMap.ext hz))
  obtain ⟨f,hf⟩ := hn
  obtain ⟨g,hg',_,_,heq⟩ := hrepl f
  have h := (localization D).1 p d (f - g) (heq p rfl)
  rw [map_sub, sub_eq_zero] at h
  exact ⟨g,hg', h ▸ hf⟩

theorem AuxiliaryTransfer.allowed_of_image (E : AuxiliaryTransfer D)
    (ht : T.IsHecke) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hm : E.HasTransfer ∧ E.MatchesBasis) (d : ↥E.basis.Δ)
    (δ : D.ΔE) (he : E.image d = some δ)
    (hg : ζ.GlobalPart S δ.1) (ha : elliptic.allowed δ.1) :
    elliptic.allowed d.val.1 := by
  obtain ⟨f,hf,hne⟩ := D.detect_global ht q hq hg ha (D.B δ.1 δ.2) ((D.B δ.1).ne_zero _)
  obtain ⟨g,hg',hfg⟩ := hm.1.2 f hf
  have h := hm.2 f g hfg d
  rw [he] at h
  apply E.basis.allowed_of_eval (E.basis.B d.val.1 d.val.2) hg'
  exact h.trans_ne hne

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}

/-- The common level with empty unramified factors. The unit has ordinary
integral one and the proper weighted factors are zero. -/
def OrbitalLevis.equalLevel (L : OrbitalLevis A) : L.Level A.V where
  full := ⟨A.T,A.D,A.C,empty A.D,emptyIndexed A.D⟩
  unit := emptyUnit A.D
  sub i := (L.levi i).places ▸
    (⟨(L.levi i).M.T,(L.levi i).M.D,(L.levi i).M.C,
      empty (L.levi i).M.D,emptyIndexed (L.levi i).M.D⟩ :
        (L.levi i).M.Enlargement (L.levi i).M.V)
  r _ := 0

theorem OrbitalLevis.equalLevel_invariant (L : OrbitalLevis A) (W : L.WeylOrders)
    (hc : A.C.EllipticInputs) (p : A.ζ.Part A.V)
    (h : ∀ i, L.equalLevel.FormulaAt W ⟨p,i⟩) :
    A.C.invariant orbital p = A.C.invariant elliptic p := by
  ext i
  let γ : A.D.Γ := ⟨p,i⟩
  have he : L.equalLevel.fullRow γ = A.C.aEll γ := by
    change (emptyIndexed A.D).aEllS A.C (emptyUnit A.D) γ = _
    by_cases hg : γ ∈ A.D.Γell
    · exact aEllS_emptyUnit _ _ _ hg
    have hz : A.C.aEll γ = 0 := not_ne_iff.mp fun hn => hg (hc.1 γ hn).1
    rw [Indexed.aEllS]
    simp only [show ∀ k, (emptyIndexed A.D).product γ k = γ from fun _ => rfl,
      hz, zero_mul, finsum_mem_zero]
  have hz : L.equalLevel.properRow W γ = 0 := by
    simp [OrbitalLevis.Level.properRow, OrbitalLevis.Level.restricted,
      CoefficientCase.Enlargement.row, equalLevel]
  change A.C.a γ = A.C.aEll γ
  exact (h i).2.2.trans (by rw [he, hz, add_zero])

/-- The invariant expansion at the common level, and the transfer and
global support hypotheses used to follow nonzero proper terms. -/
structure CoefficientCase.RangeInputs (A : CoefficientCase.{u,v,w,r} F) : Prop where
  hecke : A.T.IsHecke
  transfer : A.C.proper.Matches
  globalImage : ∀ p (x : A.C.proper.Fibre p), A.C.lower orbital x.val.1 ≠ 0 →
    A.ζ.GlobalPart A.V p
  formula : ∃ (L : OrbitalLevis A) (W : L.WeylOrders),
    ∀ γ, A.D.admissibleΓ γ → L.equalLevel.FormulaAt W γ

namespace CoefficientSystem.Resolved

variable {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hi : ∀ B ∈ X.cases, Sum.inr q ∈ B.V → B.RangeInputs)

/-- Select the allowed parts of precisely the cases of the system at `S`. -/
def admissibleRange : AdmissibleCoefficientRange.{u,v,w,r} F S where
  selected {G Z ζ T D} B p := (⟨G,Z,ζ,S,T,D,B⟩ : CoefficientCase F) ∈ X.cases ∧
    GeometricRange.elliptic.allowed p
  invariant {G Z ζ T D} B p h := by
    obtain ⟨L,W,hL⟩ := (hi _ h.1 hq).formula
    apply L.equalLevel_invariant W (X.elliptic h.1) p
    exact fun i => hL ⟨p,i⟩ ((((localization D).2.2 (ζ.weylConstant S)).1 ⟨p,i⟩).2 h.2)
  closed {G Z ζ T D} B p h x hx := by
    let e := x.val.1.1
    let E := B.proper.aux e
    let d := x.val.1.2
    have hl := ((localization E.basis).2.2 (E.character.weylConstant S)).2.1 d.val
    have ha : E.basis.admissibleΔE d.val := by
      rcases hx with hn | hn
      · have H := hi _ h.1 hq
        exact hl.2 (E.allowed_of_image H.hecke q hq (H.transfer e) d ⟨p,x.val.2⟩
          x.property (H.globalImage p x hn) h.2)
      · exact ((X.elliptic h.1).2 x.val.1 hn).2
    refine ⟨(X.lowerFamilies h.1).C e, ⟨X.auxiliary_mem h.1 e,hl.1 ha⟩, ?_⟩
    have hu := ((X.lowerFamilies h.1).uses e d).2
    rintro (_ | _)
    · exact hu.1
    · exact hu.2.trans (ite_eq_left ha)

theorem admissibleRange_covers (ha : A ∈ X.cases) (hq : Sum.inr q ∈ A.V) :
    (X.admissibleRange q hq hi).Covers A.C := by
  intro f hf
  exact ⟨fun γ hγ => ⟨ha,A.D.allowed_of_eval (A.D.A γ.1 γ.2) hf hγ⟩,
    fun δ hδ => ⟨ha,A.D.allowed_of_eval (A.D.B δ.1 δ.2) hf hδ⟩⟩

omit [DecidableEq (Place F)] in
/-- The support convention for extending the lower elliptic input by zero
at the target is separate from the pullback of admissible tests. -/
theorem admissibleParts (ha : A ∈ X.cases)
    (hs : ∀ p (x : A.C.proper.Fibre p), A.C.lower .elliptic x.val.1 ≠ 0 →
      A.D.admissibleΔE ⟨p,x.val.2⟩) : A.C.AdmissibleParts := by
  have hl := (localization A.D).2.2 (A.ζ.weylConstant A.V)
  intro p
  by_cases hp : GeometricRange.elliptic.allowed p
  · exact Or.inl ⟨fun i => (hl.1 ⟨p,i⟩).2 hp,fun j => (hl.2.1 ⟨p,j⟩).2 hp⟩
  right
  constructor
  · ext i
    exact not_ne_iff.mp fun hn => hp ((hl.1 ⟨p,i⟩).1 (((X.elliptic ha).1 ⟨p,i⟩ hn).2))
  · ext x
    change A.C.lower .elliptic x.val.1 = 0
    exact not_ne_iff.mp fun hn => hp ((hl.2.1 ⟨p,x.val.2⟩).1 (hs p x hn))

end CoefficientSystem.Resolved

end Langlands.Stabilization.Geometric
