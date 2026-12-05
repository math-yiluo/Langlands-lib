import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPLeviConjugateInduction

/-! # Multiplicity one in the Jacquet module of a conjugated induction

Let `w` lift the permutation matrix of a minimal representative `w₀` and conjugate a covered
standard Levi `M̃_A` onto `M̃_I`. For a metaplectic tensor product `τ` on `M̃_I` all of whose
support matrices are diagonal, `τ` occurs exactly once in `r^G_I (i^G_A (ʷ⁻¹τ))`. This is the
form in which the induction along the opposite parabolic is treated. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor conjugationEquiv conjugationFunctorInnerIso)

attribute [local instance] trivialCoefficientAction

universe u

section Linear

variable {r : ℕ}

/-- A permutation preserving the blocks of `B` and increasing on each of them is the
identity. -/
theorem eq_one_of_mem_blockWeyl_of_strictMono {B : BlockShape r} {u : Equiv.Perm (Fin r)}
    (hu : u ∈ Geometric.blockWeyl B)
    (hinc : ∀ i, StrictMono (fun a : Fin (B.size i) => u (B.index i a))) : u = 1 := by
  have key : ∀ a, u a = a := fun a₀ =>
    WellFoundedLT.induction (motive := fun a => u a = a) a₀ (fun a ih => by
      rcases lt_trichotomy (u a) a with h | h | h
      · have h1 := ih (u a) h
        exact absurd (u.injective h1) (ne_of_lt h)
      · exact h
      · have hub : u (u.symm a) = a := u.apply_symm_apply a
        have hblock : blockIndex B (u.symm a) = blockIndex B a := by
          rw [← hu (u.symm a), hub]
        obtain ⟨x, hx⟩ := Geometric.exists_index_of_blockIndex_eq B (a := a) rfl
        obtain ⟨y, hy⟩ := Geometric.exists_index_of_blockIndex_eq B (a := u.symm a) hblock
        have hba : u.symm a < a := by
          by_contra hnot
          have hle : a ≤ u.symm a := le_of_not_gt hnot
          have hxy : x ≤ y := by
            by_contra hyx
            have := Geometric.index_strictMono B _ (lt_of_not_ge hyx)
            rw [hx, hy] at this
            exact absurd hle (not_le.mpr this)
          have hmono := (hinc (blockIndex B a)).monotone hxy
          simp only [hx, hy, hub] at hmono
          exact absurd h (not_lt.mpr hmono)
        have h2 := ih (u.symm a) hba
        rw [hub] at h2
        exact absurd h2 (ne_of_gt hba))
  exact Equiv.ext key

end Linear

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in a covered standard Levi depends only on the projection. -/
theorem mem_kpStandardLevi_iff_of_projection_eq {x y : σ.Extension}
    (h : projection σ x = projection σ y) (J : Finset (Fin (r - 1))) :
    x ∈ kpStandardLevi σ J ↔ y ∈ kpStandardLevi σ J := by
  rw [mem_kpStandardLevi, mem_kpStandardLevi, h]

/-- Conjugation by equal elements gives isomorphic representations. -/
def conjugationFunctorObjIsoOfEq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M N : Subgroup G}
    {g g' : G} (h : g = g') (hg : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M)
    (hg' : ∀ x : G, x ∈ N ↔ g'⁻¹ * x * g' ∈ M) (A : SmoothRep.{0, u, u} ℂ M) :
    (conjugationFunctor g hg).obj A ≅ (conjugationFunctor g' hg').obj A := by
  subst h
  exact Iso.refl _

/-- The term of the geometric lemma whose root sets are the whole source and target Levis is
the conjugate of the original representation. -/
def kpGeometricConjugateGradeIso {A A' Iw Jw : Finset (Fin (r - 1))} (hIw : Iw ⊆ A)
    (hJw : Jw ⊆ A') (hIwA : Iw = A) (hJwA : Jw = A') (g : σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw)
    (hgA : ∀ x : σ.Extension, x ∈ kpStandardLevi σ A' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ A)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ A)) :
    letI := D.topology
    (kpLeviInduction.{u, u} σ D hn hJw).obj
        ((conjugationFunctor g hg).obj ((kpLeviJacquet.{u, u} σ D hn hIw).obj ρ)) ≅
      (conjugationFunctor g hgA).obj ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  subst hIwA hJwA
  exact kpLeviInductionSelfIso σ hn D hJw _ ≪≫
    (conjugationFunctor g hg).mapIso (kpLeviJacquetSelfIso σ hn D hIw ρ)

end Cover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 16000000 in
/-- **Multiplicity one for a conjugated induction.** Let `I` be the root set of a nonempty block
shape, `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` a metaplectic tensor product of irreducible genuine representations
on `M̃_I`, and `w` a lift of the permutation matrix of a minimal representative `w₀` for the
root sets `A` and `I` with `M̃_I = w M̃_A w⁻¹`. If every support matrix of `π` is diagonal and
map data with cochain `1` exist for all block shapes, then `τ` occurs with Jordan–Hölder
multiplicity one in `r^G_I (i^G_A (ʷ⁻¹τ))`. -/
theorem hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_conj_of_diagonal
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I A : Finset (Fin (r - 1))} (hB : 0 < (kpRootShape r I).length)
    (π : ∀ i : Fin (kpRootShape r I).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((kpRootShape r I).size i))
        (D ((kpRootShape r I).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) ((kpRootShape r I).leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    (hdiag : ∀ P : Fin (kpRootShape r I).length → Fin (kpRootShape r I).length →
        Multiset (KPWeakClass hn K H c D ε),
      IsKPSupportMatrix hn hA K H c D ε (kpRootShape r I) π P → ∀ i j, i ≠ j → P i j = 0)
    {w₀ : Equiv.Perm (Fin r)}
    (hw₀ : IsMinimalRepresentative (kpRootShape r A) (kpRootShape r I) w₀)
    (w : (𝒢 r).Extension) (hwP : projection (𝒢 r) w = permutation r F w₀)
    (hwA : ∀ x : (𝒢 r).Extension,
      x ∈ kpStandardLevi (𝒢 r) A ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi (𝒢 r) I) :
    letI := (D r).topology
    HasJordanHolderMultiplicity
      ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
        ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ A)).obj
          ((conjugationFunctor w⁻¹ hwA).obj τ.obj))).obj
      τ.obj.obj 1 := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  have hτirr : τ.obj.IsIrreducible := hτ.1
  let τ' := (conjugationFunctor w⁻¹ hwA).obj τ.obj
  have hτ' : τ'.IsIrreducible := (smoothPullback_isIrreducible_iff _ τ.obj).mpr hτirr
  have hgA : ∀ x : (𝒢 r).Extension,
      x ∈ kpStandardLevi (𝒢 r) I ↔ w⁻¹ * x * w ∈ kpStandardLevi (𝒢 r) A := fun x => by
    rw [hwA]
    have hx : w⁻¹⁻¹ * (w⁻¹ * x * w) * w⁻¹ = x := by group
    rw [hx]
  have hwPinv : projection (𝒢 r) w⁻¹ = permutation r F w₀⁻¹ := by
    rw [map_inv, hwP, map_inv]
  -- `w₀` carries the blocks of `A` into those of `I` and `w₀⁻¹` the blocks of `I` into those
  -- of `A`.
  have hsA : BlocksInto A I w₀ := blocksInto_of_kpStandardLevi_conj (𝒢 r) hwP hgA
  have hsI : BlocksInto I A w₀⁻¹ := blocksInto_of_kpStandardLevi_conj (𝒢 r) hwPinv hwA
  let X := (kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
    ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ A)).obj τ')
  have hXfin : X.HasFiniteLength :=
    kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible (𝒢 r) (D r) hn
      (Finset.subset_univ A) (Finset.subset_univ I) τ' hτ'
  obtain ⟨l, s, e, hs⟩ := kpLeviGeometricLemma F r n (𝒢 r) (D r) hn A I Finset.univ
    (Finset.subset_univ A) (Finset.subset_univ I) τ'
  have hcount : ∀ j : Fin l, HasJordanHolderMultiplicity (s.gradedRepresentation j) τ.obj.obj
      (if (e j).val = w₀ then 1 else 0) := by
    intro j
    obtain ⟨Iw, Jw, hIw, hJw, g, -, hgP, hIwc, hg, ⟨eg⟩⟩ := hs j
    let Gj := s.smoothGradedObject j
    have hGfin : Gj.HasFiniteLength :=
      Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hXfin
        (ObjectRepFiltration.smoothGradedObject_isSubquotient s j)
    split_ifs with hj1
    · -- The term of `w₀` is `τ`.
      have hgw : projection (𝒢 r) g = projection (𝒢 r) w := by rw [hgP, hj1, hwP]
      have hconj : ∀ x : (𝒢 r).Extension,
          g * x * g⁻¹ ∈ kpStandardLevi (𝒢 r) I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi (𝒢 r) I :=
        fun x => mem_kpStandardLevi_iff_of_projection_eq (𝒢 r)
          (by simp only [map_mul, map_inv, inv_inv, hgw]) I
      have hconj' : ∀ x : (𝒢 r).Extension,
          g⁻¹ * x * g ∈ kpStandardLevi (𝒢 r) A ↔ w⁻¹ * x * w ∈ kpStandardLevi (𝒢 r) A :=
        fun x => mem_kpStandardLevi_iff_of_projection_eq (𝒢 r)
          (by simp only [map_mul, map_inv, hgw]) A
      have hIwA : Iw = A := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x =>
        ⟨fun hx => ((hIwc x).mp hx).1,
          fun hx => (hIwc x).mpr ⟨hx, (hconj x).mpr ((hwA x).mp hx)⟩⟩
      have hJwI : Jw = I := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x => by
        rw [hg x, hIwA, hconj', ← hgA]
      have hgA' : ∀ x : (𝒢 r).Extension,
          x ∈ kpStandardLevi (𝒢 r) I ↔ g⁻¹ * x * g ∈ kpStandardLevi (𝒢 r) A := fun x => by
        rw [hconj', ← hgA]
      have hgwI : g * w⁻¹ ∈ kpStandardLevi (𝒢 r) I := by
        rw [mem_kpStandardLevi, map_mul, map_inv, hgw, mul_inv_cancel]
        exact one_mem _
      let e₁ : Gj ≅ τ.obj := eg ≪≫
        kpGeometricConjugateGradeIso (𝒢 r) (D r) hn hIw hJw hIwA hJwI g hg hgA' τ' ≪≫
        Aubert.General.conjugationFunctorCompIsoApp w⁻¹ g hwA hgA' τ.obj ≪≫
        conjugationFunctorInnerIso ⟨g * w⁻¹, hgwI⟩ τ.obj
      have hGirr : Gj.IsIrreducible := SmoothRep.isIrreducible_of_iso e₁.symm hτirr
      have h1 := Classification.UnlinkedSocleProduct.hasJordanHolderMultiplicity_one hGirr
        (SmoothRep.equivOfIso e₁)
      exact (equivJordanHolderMultiplicityTransport ℂ _ Gj.obj (s.gradedRepresentation j)
        τ.obj.obj τ.obj.obj (Representation.Equiv.refl _) (Representation.Equiv.refl _) 1).mp h1
    · -- No other term contains `τ`.
      let M : SmoothRep.FiniteLengthObject ℂ (kpStandardLevi (𝒢 r) I) := ⟨Gj, hGfin⟩
      have hzero : SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity M τ.obj = 0 := by
        by_contra hne
        have hsq := (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient M τ.obj hτirr).mp
          (Nat.pos_of_ne_zero hne)
        have hsq' := hsq.of_iso_right eg
        obtain ⟨J₀, hJ₀, ρc, hρc, hcusp, hsub₁, hwJ, hsb, hsq₂⟩ :=
          exists_cuspidalData_of_isSubquotient_kpGeometricGrade (𝒢 r) (D r) hn hIw hJw
            (e j).property.1 g hgP hg τ' τ.obj hτ' hτirr hsq'
        have hJ₀A : J₀ ⊆ A := hJ₀.trans hIw
        -- The first datum `(w₀ J₀, ʷρ_c)`.
        have hw₀J : IsMinimalRepresentative (kpRootShape r J₀) (kpRootShape r I) w₀ :=
          IsMinimalRepresentative.kp_mono hw₀ hJ₀A (Finset.Subset.refl I)
        have hs₀ : BlocksInto J₀ I w₀ := hsA.mono_left hJ₀A
        have hgJ₁ := mem_kpStandardLevi_conjugateRoots_iff (𝒢 r) hw₀J hs₀ hwP
        let ρ₁ := (conjugationFunctor w hgJ₁).obj ρc
        have hρ₁ : ρ₁.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρc).mpr hρc
        have hρ₁c : IsKPStandardCuspidal (𝒢 r) (D r) hn (conjugateRoots J₀ w₀) ρ₁ :=
          IsKPStandardCuspidal.of_conjugate (𝒢 r) (D r) hn kpLeviParabolicGeometry
            kpLeviParabolicStages kpLeviCuspidalGeometricLemma (Finset.subset_univ J₀)
            (Finset.subset_univ _) ρc ρ₁ hcusp w (by rw [kpStandardLevi_univ]; trivial)
            ⟨w₀, hwP⟩ hgJ₁ ⟨Iso.refl _⟩
        let eτ : (conjugationFunctor w hgA).obj τ' ≅ τ.obj :=
          Aubert.General.conjugationFunctorCompIsoApp w⁻¹ w hwA hgA τ.obj ≪≫
            conjugationFunctorInnerIso ⟨w * w⁻¹, by rw [mul_inv_cancel]; exact one_mem _⟩
              τ.obj
        let eCI := kpLeviInductionConjugationIso (𝒢 r) (D r) hn hJ₀A hw₀J hs₀ w hwP hgA hgJ₁ ρc
        obtain ⟨f₁, hf₁⟩ := hsub₁
        let f : τ.obj ⟶ (kpLeviInduction.{u, u} (𝒢 r) (D r) hn (conjugateRoots_subset hs₀)).obj
            ρ₁ := eτ.inv ≫ (conjugationFunctor w hgA).map f₁ ≫ eCI.hom
        have hcf : Function.Injective (SmoothRep.hom ((conjugationFunctor w hgA).map f₁)) := hf₁
        have hf : Function.Injective (SmoothRep.hom f) :=
          (SmoothRep.hom_hom_injective eCI).comp (hcf.comp (SmoothRep.hom_hom_injective eτ.symm))
        -- The second datum `(w J₀, ᵍρ_c) = ((w w₀⁻¹)(w₀ J₀), ^{g w⁻¹}(ʷρ_c))`.
        let h := g * w⁻¹
        have hhP : projection (𝒢 r) h = permutation r F ((e j).val * w₀⁻¹) := by
          simp only [h, map_mul, map_inv, hgP, hwP]
        have hgJ₂ := mem_kpStandardLevi_conjugateRoots_iff (𝒢 r) hwJ hsb hgP
        have hh : ∀ x : (𝒢 r).Extension, x ∈ kpStandardLevi (𝒢 r) (conjugateRoots J₀ (e j).val) ↔
            h⁻¹ * x * h ∈ kpStandardLevi (𝒢 r) (conjugateRoots J₀ w₀) := by
          intro x
          have hx : w⁻¹ * (h⁻¹ * x * h) * w = g⁻¹ * x * g := by simp only [h]; group
          rw [hgJ₂, hgJ₁, hx]
        have hhw : h * w = g := by simp only [h]; group
        let E : (conjugationFunctor h hh).obj ρ₁ ≅ (conjugationFunctor g hgJ₂).obj ρc :=
          Aubert.General.conjugationFunctorCompIsoApp w h hgJ₁ hh ρc ≪≫
            conjugationFunctorObjIsoOfEq hhw _ hgJ₂ ρc
        have hsq₃ := hsq₂.of_iso_right
          ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn ((conjugateRoots_subset hsb).trans hJw)).mapIso
            E.symm)
        -- `w w₀⁻¹` is increasing on the blocks of `I`.
        have hu_inc : ∀ i, StrictMono (fun a : Fin ((kpRootShape r I).size i) =>
            ((e j).val * w₀⁻¹) ((kpRootShape r I).index i a)) := by
          intro i a b hab
          simp only [Equiv.Perm.mul_apply]
          have hblkI : kpBlock I ((kpRootShape r I).index i a) =
              kpBlock I ((kpRootShape r I).index i b) := by
            simp [kpBlock]
          have h1 : w₀⁻¹ ((kpRootShape r I).index i a) < w₀⁻¹ ((kpRootShape r I).index i b) :=
            IsMinimalRepresentative.inv_lt_of_lt hw₀ hblkI (Geometric.index_strictMono _ _ hab)
          exact IsMinimalRepresentative.lt_of_lt (e j).property.1 (hsI _ _ hblkI) h1
        obtain ⟨P, hP, hPdiag⟩ := exists_isKPSupportMatrix_of_rootData hn K H c D ε hA hmd hB π
          hπ m ω τ hτ (conjugateRoots_subset hs₀) ((conjugateRoots_subset hsb).trans hJw) ρ₁ hρ₁
          hρ₁c ⟨f, hf⟩ hu_inc h hhP hh hsq₃
        have hu1 := eq_one_of_mem_blockWeyl_of_strictMono (hPdiag (hdiag P hP)) hu_inc
        exact hj1 (mul_inv_eq_one.mp hu1)
      have hw := SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity_witness M τ.obj
      rw [hzero] at hw
      exact (equivJordanHolderMultiplicityTransport ℂ _ Gj.obj (s.gradedRepresentation j)
        τ.obj.obj τ.obj.obj (Representation.Equiv.refl _) (Representation.Equiv.refl _) 0).mp hw
  choose lengths t ht hct using hcount
  obtain ⟨T, hT, hTc⟩ := jordanHolderFiltrationAdditivity ℂ (kpStandardLevi (𝒢 r) I) X.obj
    τ.obj.obj l s lengths (fun j => if (e j).val = w₀ then 1 else 0) fun j => ⟨t j, ht j, hct j⟩
  refine ⟨_, T, hT, hTc.trans ?_⟩
  have hwU : w₀ ∈ Geometric.blockWeyl (kpRootShape r Finset.univ) := by
    have hmem : w ∈ kpStandardLevi (𝒢 r) Finset.univ := by
      rw [kpStandardLevi_univ]
      trivial
    have h1 : projection (𝒢 r) w ∈ (kpRootShape r Finset.univ).leviSubgroup F := hmem
    rw [hwP] at h1
    exact (CuspidalSupport.permutation_mem_levi_iff _ w₀).mp h1
  let one : KPLeviMinimalReps A I Finset.univ := ⟨w₀, hw₀, hwU⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_eq_one]
  refine ⟨e.symm one, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [Equiv.eq_symm_apply]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Family

end Langlands.KazhdanPatterson
