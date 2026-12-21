import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.Endoscopy.Weighted.RootOrbitCoroot

/-! # Signed cocharacters and the pairing on a symmetric root orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal LocalDuality TwistedConjugacy StableOrbit Representation Multiplicative

section
variable {Γ A B U V W U' V' : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [CommGroup B]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] [CommGroup U] [CommGroup V]
  [Group W] [CommGroup U'] [CommGroup V'] {C : TorusComplex Γ U V} {D : TorusComplex W U' V'}
  (j : KernelTorusMap A C) (f : B →* A) (hf : ∀ (σ : Γ) b, f (σ • b) = σ • f b)

/-- Precompose a map into the kernel of a torus differential with an
 equivariant map on geometric points. -/
def KernelTorusMap.precomp (hf : ∀ (σ : Γ) b, f (σ • b) = σ • f b) : KernelTorusMap B C where
  incl := j.incl.comp f
  equivariant σ b := by simp only [MonoidHom.comp_apply, hf, j.equivariant]
  killed b := j.killed (f b)
  regular g hg := j.regular (f ∘ g) (hg.comp f)

theorem KernelTorusMap.character_precomp (P : TorusComplex.Pairing C D)
    {z : (W → U') × V'} (hz : D.IsCycle z) :
    (j.precomp f hf).character P hz = (j.character P hz).comp (mapContinuousH1Hom f hf) := by
  apply MonoidHom.ext
  rintro ⟨_, c, hc, rfl⟩
  change (j.precomp f hf).character P hz (lcClass c hc) =
    j.character P hz (lcClass (mapCocycle f hf c) (hc.comp f))
  exact ((j.precomp f hf).character_class P hz c hc).trans
    (j.character_class P hz (mapCocycle f hf c) (hc.comp f)).symm
end

/-- A cocharacter reversed by an element of the acting group gives a
 torsion class in coinvariants, killed by two. -/
def reversedClass {Γ M : Type*} [Group Γ] [AddCommGroup M] (ρ : Representation ℤ Γ M)
    (y : M) (σ : Γ) (hy : ρ σ y = -y) : Multiplicative (TorsionCoinvariants ρ) :=
  ofAdd ⟨Coinvariants.mk ρ y, by
    refine ⟨⟨(2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (2 : ℤ) • Coinvariants.mk ρ y = 0
    have h := Coinvariants.mk_self_apply ρ σ y
    rw [hy, map_neg] at h
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h⟩

open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
universe u
variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  (s : fixedDual (torusAction F K T)) (y : cocharacterLattice (baseChanged F K T))
  (σ : Gal(K/F)) (hy : torusAction F K T σ y = -y)

include hy in
theorem descendedTate_reversed : ∃ c : TorusH1 F K T,
    descendedTate F K T hT s c = s.val (ofAdd y) := by
  obtain ⟨d, hd⟩ := (torusDuality F K T hT).1.2.2.1.exists
  refine ⟨d.symm (reversedClass _ y σ hy), ?_⟩
  rw [descendedTate_eq_iff, ← hd, d.apply_symm_apply]
  rfl

variable {A U V W U' V' : Type*} [CommGroup A] [MulDistribMulAction Gal(K/F) A]
  [CommGroup U] [CommGroup V] [Group W] [CommGroup U'] [CommGroup V']
  {C : TorusComplex Gal(K/F) U V} {D : TorusComplex W U' V'}

include hy hT in
theorem KernelTorusMap.character_ne_of_reversed (j : KernelTorusMap A C)
    (f : affinePoints T.toGrp (CommAlgCat.of F K) →* A)
    (hf : ∀ (σ : Gal(K/F)) b, f (σ • b) = σ • f b)
    (P : TorusComplex.Pairing C D) {z : (W → U') × V'} (hz : D.IsCycle z)
    (hres : (j.precomp f hf).character P hz = descendedTate F K T hT s)
    (hs : s.val (ofAdd y) ≠ 1) : j.character P hz ≠ 1 := by
  obtain ⟨c, hc⟩ := descendedTate_reversed F K T hT s y σ hy
  intro h
  rw [← hres, character_precomp, h] at hc
  exact hs hc.symm

section
open RootCharacter RootOrbitUnits
variable {F K L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  [NormedField L] [Algebra F L] [FiniteDimensional F L] [Algebra L K]
  [IsScalarTower F L K] [IsGalois L K]
  {C : TorusComplex Gal(K/F) U V} [TopologicalSpace W]

/-- The quadratic evaluation for a coroot orbit detected by a reversed
 cocharacter of an algebraic torus mapping to the norm-one tuples. -/
theorem RootOrbitUnits.Coroot.pair_product_of_reversed
    {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ K) (r : Coroot τ C)
    (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (f : affinePoints T.toGrp (CommAlgCat.of F K) →* normOne τ K)
    (hf : ∀ (σ : Gal(K/F)) b, f (σ • b) = σ • f b)
    (P : TorusComplex.Pairing C D) (a : torusActions W (geometricDual F K T))
    (h : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K T))
    (q : V' →* geometricDual F K T) (he : ∀ σ v, q (D.act₁ σ v) = a σ (q v))
    (hd : ∀ u, q (D.d u) = 1)
    (hn : TorusComplex.Natural ((r.kernelMap hτ g reg).precomp f hf).classMap
      (TorusComplex.projection (B' := geometricDual F K T) D a q he hd)
      (tateClassPairing F K T hT a h) P)
    {z : (W → U') × V'} (hz : D.IsCycle z) (s : fixedDual (torusAction F K T))
    (hs : s.val = q z.2) (y : cocharacterLattice (baseChanged F K T))
    (σ : Gal(K/F)) (hy : torusAction F K T σ y = -y) (hne : s.val (ofAdd y) ≠ 1)
    (χ : fixedUnits τ.toRingEquiv →* ℂˣ)
    (hk : ∀ x, χ x = 1 ↔ x ∈ (relativeNorm τ.toRingEquiv hτ).range) (x : fixedUnits τ.toRingEquiv) :
    P.pair (r.inversionProduct g x, 1) z = χ x := by
  refine r.pair_product hτ g reg P hz ?_ χ hk x
  exact KernelTorusMap.character_ne_of_reversed F K T hT s y σ hy _ f hf P hz
    (descendedTate_restrict F K T hT _ P a h q he hd hn hz s hs) hne
end

end Langlands.Endoscopy.Weighted
