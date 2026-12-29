import Langlands.Endoscopy.TransferFactor.ArchCentralFixed

/-! # Fixed central translates represented by finite sums of tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

universe u

variable {X R : Type*} {E : X → R → ℂ} {d : X → ℂ}

/-- Each finite list of combinations involves only finitely many tests. -/
theorem Interpolates.finiteSums (h : Interpolates E d) :
    Interpolates (Finsupp.linearCombination ℂ E) (Finsupp.linearCombination ℂ d) := by
  classical
  intro s
  obtain ⟨c, hc⟩ := h (s.biUnion Finsupp.support)
  refine ⟨c, fun p hp => ?_⟩
  have he (x : X) (hx : x ∈ p.support) :
      Finsupp.linearCombination ℂ (E x) c = d x :=
    hc x (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  calc
    _ = ∑ x ∈ p.support, p x * Finsupp.linearCombination ℂ (E x) c := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
    _ = _ := Finset.sum_congr rfl fun x hx => congrArg (p x * ·) (he x hx)

/-- Equality of weighted **sums** of rows for each central translate. -/
def AlignedSums {Z : Type*} [Group Z] (E : X → R → ℂ) (a : Z →* ℂˣ)
    (S T : Z → X →₀ ℂ) : Prop :=
  ∀ z, Finsupp.linearCombination ℂ E (T z) =
    (a z : ℂ) • Finsupp.linearCombination ℂ E (S z)

namespace AlignedSums

variable {Z : Type*} [Group Z] {a : Z →* ℂˣ} {S T : Z → X →₀ ℂ}

/-- Both row vectors undergo a common change of coordinates, with a relative character. -/
theorem of_move (move : Z → (R → ℂ) → (R → ℂ))
    (hs : ∀ z, Finsupp.linearCombination ℂ E (S z) =
      move z (Finsupp.linearCombination ℂ E (S 1)))
    (ht : ∀ z, Finsupp.linearCombination ℂ E (T z) =
      (a z : ℂ) • move z (Finsupp.linearCombination ℂ E (T 1)))
    (h : Finsupp.linearCombination ℂ E (S 1) = Finsupp.linearCombination ℂ E (T 1)) :
    AlignedSums E a S T := by
  intro z
  rw [hs z, ht z, h]

theorem values (h : AlignedSums E a S T) (hd : Interpolates E d) (z : Z) :
    Finsupp.linearCombination ℂ d (T z) =
      (a z : ℂ) * Finsupp.linearCombination ℂ d (S z) :=
  hd.finiteSums.scale_eq (fun r => congrFun (h z) r)

end AlignedSums

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {m : A.Measures D ha} {f : Test G} {g : A.FunctionSpace D}
  {S T : positiveTwistedCentre θ → X →₀ ℂ} {a : positiveTwistedCentre θ →* ℂˣ}

/-- For each linked conorm, one common interpolable functional computes both
orbital integrals from the given sums at all corresponding translates. -/
def ConormSums (m : A.Measures D ha) (f : Test G) (g : A.FunctionSpace D)
    (E : X → R → ℂ) (S T : positiveTwistedCentre θ → X →₀ ℂ) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, ∃ d : X → ℂ, Interpolates E d ∧
      (∀ z, U.pair.orbital (translate z f) = Finsupp.linearCombination ℂ d (S z)) ∧
      (∀ z, r.orbital (shift A D (m.n z) g) = Finsupp.linearCombination ℂ d (T z))

namespace ConormSums

theorem weighted (h : ConormSums m f g E S T) (he : AlignedSums E a S T)
    (z : positiveTwistedCentre θ) (U : AdmissibleTriple D) (q : A.M.FPoints D)
    (link : U.A.Links A D U.point q) (r : A.OrbitalData D q) :
    r.orbital (shift A D (m.n z) g) = (a z : ℂ) * U.pair.orbital (translate z f) := by
  obtain ⟨d, hd, hs, ht⟩ := h U q link r
  rw [hs, ht, he.values hd]

theorem matchesTranslates (h : ConormSums m f g E S T) (he : AlignedSums E a S T)
    (hc : a = 1) : MatchesTranslates m f g := by
  intro z U q link r
  rw [h.weighted he z U q link r, hc, MonoidHom.one_apply, Units.val_one, one_mul]

theorem matchesTranslates_of_exponent (h : ConormSums m f g E S T) (he : AlignedSums E a S T)
    (hG : IsConnectedReductive G) {n : ℕ} (hn : n ≠ 0) (hc : ∀ z, a z ^ n = 1) :
    MatchesTranslates m f g := by
  apply h.matchesTranslates he
  apply MonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := exists_root hG z hn
  rw [map_pow, hc, MonoidHom.one_apply]

theorem averagedMatching (h : ConormSums m f g E S T) (he : AlignedSums E a S T)
    (hc : a = 1) (H : Inputs.{u}) {hG : IsConnectedReductive G}
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) (M : EllipticMeasures hG θ)
    (hf : IsTest hG f) (hg : A.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged H hθ hr M m hf hg (h.matchesTranslates he hc)

end ConormSums

end Langlands.Endoscopy.TransferFactor.ArchCentral
