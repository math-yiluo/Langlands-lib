import Langlands.Endoscopy.TwistedTransferFactor.Omega
import Langlands.Endoscopy.TwistedTransferFactor.ReductivePairingProof

/-! # The central representative and normalization of the twisting character

The normalized character laws use `TransferFactor.Toral.IsTorusCorrespondence` through the
descended reductive pairing. Inverting the character in the renormalized convention requires no
extra pairing hypothesis.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor CentreLattice

universe u
attribute [local instance] pointsTopology

namespace Convention

variable {A B : Type*} [Group A] [Group B] (n : Convention)

theorem normalize_twice (χ : A →* ℂˣ) : n.normalize (n.normalize χ) = χ := by
  cases n with
  | prime => rfl
  | renormalized => exact MonoidHom.ext fun x => inv_inv (χ x)

theorem normalize_one : n.normalize (1 : A →* ℂˣ) = 1 := by
  cases n with
  | prime => rfl
  | renormalized => exact MonoidHom.ext fun _ => inv_one (G := ℂˣ)

theorem normalize_mul (χ ψ : A →* ℂˣ) : n.normalize (χ * ψ) = n.normalize χ * n.normalize ψ := by
  cases n with
  | prime => rfl
  | renormalized => exact MonoidHom.ext fun x => mul_inv (χ x) (ψ x)

theorem normalize_comp (χ : A →* ℂˣ) (f : B →* A) :
    n.normalize (χ.comp f) = (n.normalize χ).comp f := by
  cases n <;> rfl

end Convention

namespace CentralPairing

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {σ : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {P : TorusPairingFamily F K W}
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {e : CentreChart σ hG L}
  {b c : Cochain K W hG} {χ ψ : rationalPoints G →* ℂˣ} {n : Convention}

section Pairing

variable [IsSepClosure F K]

theorem corresponds_unique (hP : Toral.IsTorusCorrespondence F K σ art P) (n : Convention)
    (hb : Cocycle σ hG b) : ∃! χ, Corresponds σ P n hG b χ := by
  obtain ⟨φ, hφ, hu⟩ := pairs_unique hP hb
  refine ⟨n.normalize φ, ?_, fun χ hχ => ?_⟩
  · change Pairs σ P hG b (n.normalize (n.normalize φ))
    rwa [Convention.normalize_twice]
  · rw [← hu _ hχ, Convention.normalize_twice]

theorem corresponds_mul (hP : Toral.IsTorusCorrespondence F K σ art P)
    (h : Corresponds σ P n hG b χ) (k : Corresponds σ P n hG c ψ) :
    Corresponds σ P n hG (b * c) (χ * ψ) := by
  rw [Corresponds, Convention.normalize_mul]
  exact pairs_mul hP h k

theorem corresponds_pull (hP : Toral.IsTorusCorrespondence F K σ art P)
    (hH : IsConnectedReductive H) (f : H ⟶ G) (h : Corresponds σ P n hG b χ) :
    Corresponds σ P n hH (restrict hH hG f b) (χ.comp (rationalPoints.map f)) := by
  rw [Corresponds, Convention.normalize_comp]
  exact pairs_pull hP hH hG f h

theorem corresponds_boundary (hP : Toral.IsTorusCorrespondence F K σ art P)
    (n : Convention) (hG : IsConnectedReductive G) (t : Points (fundamentalGroup F G K hG)) :
    Corresponds σ P n hG (boundary σ hG t) 1 := by
  rw [Corresponds, Convention.normalize_one]
  exact pairs_boundary hP hG t

/-- The same character works for both cohomologous representatives. -/
theorem corresponds_change (hP : Toral.IsTorusCorrespondence F K σ art P) (hc : Cocycle σ hG c)
    (t : Points (fundamentalGroup F G K hG)) :
    Corresponds σ P n hG (c * boundary σ hG t) χ ↔ Corresponds σ P n hG c χ := by
  have add : ∀ φ, Corresponds σ P n hG c φ → Corresponds σ P n hG (c * boundary σ hG t) φ := by
    intro φ h
    have he : φ * 1 = φ := MonoidHom.ext fun x => mul_one (φ x)
    rw [← he]
    exact corresponds_mul hP h (corresponds_boundary hP n hG t)
  refine ⟨fun h => ?_, add χ⟩
  obtain ⟨φ, hφ, _⟩ := corresponds_unique hP n hc
  have he := (corresponds_unique hP n (cocycle_mul hc (cocycle_boundary σ hG t))).unique h (add φ hφ)
  exact he.symm ▸ hφ

theorem omega_iff (hr : Represents e a b) : Omega P n e a χ ↔ Corresponds σ P n hG b χ := by
  refine ⟨?_, fun h => ⟨b, hr, h⟩⟩
  rintro ⟨c, hc, h⟩
  have he : c = b := funext fun w => e.embedding.injective ((hc w).trans (hr w).symm)
  exact he ▸ h

end Pairing

variable [TopologicalSpace W]

private theorem represents_continuous (hr : Represents e a b) (ha : Continuous a) : Continuous b := by
  rw [e.embedding.isEmbedding.continuous_iff, show e.j ∘ b = a from funext hr]
  exact ha

private theorem matrix_cocycle (hr : Represents e a b) (ht : Continuous b) (hb : Cocycle σ hG b) :
    IsCocycle L.toMatrixLGroup a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← show e.j ∘ b = a from funext hr]
    exact e.embedding.continuous.comp ht
  · intro w
    rw [← e.image]
    exact ⟨b w, hr w⟩
  · intro x hx w
    rw [← hr, ← hr, ← hr, hb _ _, map_mul, e.action x hx]

/-- Lift the conjugation cocycle using the range condition and check the law using a section. -/
private theorem lift_conjugation (e : CentreChart σ hG L) (D : EndoscopicDatum L a) :
    ∃ c, Represents e D.cocycle c ∧ Cocycle σ hG c := by
  have hm : ∀ w, D.cocycle w ∈ e.j.range := by rw [e.image]; exact D.isCocycle.2.1
  choose c hc using fun w => MonoidHom.mem_range.mp (hm w)
  refine ⟨c, hc, ?_⟩
  obtain ⟨s, _, hs⟩ := D.split
  intro w v
  have h := D.isCocycle.2.2 (s w) (D.le (hs w).1) v
  have hact := e.action (s w) (D.le (hs w).1) (c v)
  rw [(hs w).2] at h hact
  apply e.embedding.injective
  rw [map_mul, hact, hc, hc, hc, h]

/-- In the coboundary convention of `CentralPairing`, the fixed parameter is the conjugation
cocycle times the boundary of the central correcting element. -/
private theorem recover (D : EndoscopicDatum L a) (hc : Represents e D.cocycle c) :
    ∃ t, Represents e a (c * boundary σ hG t) ∧ Continuous (c * boundary σ hG t) := by
  obtain ⟨z, hz, he⟩ := D.cohomologous
  rw [← e.image] at hz
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨s, hs, hsec⟩ := D.split
  have hm (w : W) := he (s w) (D.le (hsec w).1)
  have eq (w : W) : a w = D.cocycle w * ((s w).1 * e.j t * (s w).1⁻¹ * (e.j t)⁻¹) := by
    have h := hm w
    rw [(hsec w).2] at h
    rw [h]
    group
  have hr : Represents e a (c * boundary σ hG t) := by
    intro w
    have hact := e.action (s w) (D.le (hsec w).1) t
    rw [(hsec w).2] at hact
    rw [Pi.mul_apply, boundary, map_mul, map_mul, map_inv e.j t, hact, hc, eq]
  refine ⟨t, hr, represents_continuous hr ?_⟩
  rw [show a = fun w => D.cocycle w * ((s w).1 * e.j t * (s w).1⁻¹ * (e.j t)⁻¹) from funext eq]
  exact D.isCocycle.1.mul (((hs.fst.mul continuous_const).mul hs.fst.inv).mul continuous_const)

end CentralPairing

open CentralPairing

/-- The two normalized characters depend only on the class of the twisting parameter. -/
theorem omegaCharacter : OmegaStatement.{u} := by
  intro F K W _ _ _ _ _ _ σ art P hP G hG L e a D
  obtain ⟨c, hc, hcc⟩ := lift_conjugation e D
  obtain ⟨t, hr, ht⟩ := recover D hc
  have hb := cocycle_mul hcc (cocycle_boundary σ hG t)
  have hu (n : Convention) : ∃! χ, Omega P n e a χ := by
    simp only [omega_iff hr]
    exact corresponds_unique hP n hb
  refine ⟨matrix_cocycle hr ht hb, ⟨_, ⟨hr, ht, hb⟩, ?_⟩, hu, ?_, fun _ => Iff.rfl, ?_⟩
  · intro d hd
    exact funext fun w => e.embedding.injective ((hd.1 w).trans (hr w).symm)
  · intro n χ
    rw [omega_iff hr, omega_iff hc]
    exact corresponds_change hP hcc t
  · intro ha n χ
    have h1 : Omega P n e a 1 := by
      refine ⟨_, ?_, corresponds_boundary hP n hG 1⟩
      intro w
      have he : boundary σ hG 1 w = 1 := by
        apply MonoidHom.ext
        intro x
        change (1 : ℂˣ) * 1⁻¹ = 1
        simp
      rw [he, map_one, ha]
      rfl
    exact ⟨fun h => (hu n).unique h h1, fun he => he.symm ▸ h1⟩

end Langlands.Endoscopy.TwistedTransferFactor
