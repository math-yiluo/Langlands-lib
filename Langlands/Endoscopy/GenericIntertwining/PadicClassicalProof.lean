import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.Endoscopy.GenericIntertwining.PadicLeftCocycleProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinnedProof
import Langlands.Endoscopy.SU21.QuadraticConstantProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift Aubert.General
open scoped Classical

universe u v l g d

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {ψ : AdditiveCharacter F E} {k : Kind} {n : ℕ} {L M N : Levi k n}

private theorem sign_sq (S : Splitting F E ψ) : S.sign ^ 2 = 1 := by
  cases S with
  | split =>
    ext g
    simp [Splitting.sign, pow_two]
  | quadratic _ _ _ _ hs _ => exact hs

/-- The two characters of the permutation action for an index two Weil subgroup. -/
theorem pair_pinned (B : FieldData F E ψ)
    (hi : ((weilSubgroup F B.L).subgroupOf (weilSubgroup F E)).index = 2)
    (η : weilSubgroup F E →ₜ* ℂˣ) (hs : η ^ 2 = 1)
    (hk : ∀ w, η w = 1 ↔ w.val ∈ weilSubgroup F B.L) :
    induce F E B.L B.le (trivialLine.{u,v} F B.L) = Shape.pinned η .pair := by
  let T := FiniteRepresentation.continuousCharacterLine.{u,max u v}
    (1 : weilSubgroup F B.L →ₜ* ℂˣ)
  have ht : trivialLine.{u,v} F B.L =
      ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F B.L) ⟨T.val, T.property⟩ := rfl
  rw [ht, induce_ofRepresentation]
  refine SU21.QuadraticInduction.ofRepresentation_induce_eq _ hi
    (fun _ v => one_smul ℂ v) ULift.moduleEquiv _ η (fun g h => (hk g).2 h) ?_
  intro g hg
  have hn : η g ≠ 1 := fun he => hg ((hk g).1 he)
  have he : (η g : ℂ) ^ 2 = 1 := by
    have := congrArg (fun f : weilSubgroup F E →ₜ* ℂˣ => (f g : ℂ)) hs
    simpa [pow_two] using this
  exact Units.ext ((sq_eq_one_iff.mp he).resolve_left fun h => hn (Units.ext h))

private theorem shape_split (hL : L.Standard) (hf : Form L) (hs : ∀ α, L.galois.act α = α)
    {z : Lattice n} (hz : z ∈ labels L) : shape L z = .split := by
  rcases (classicalOrbitFibre k n L hL hf z hz).2 with ⟨hu, hp, _⟩ | ⟨α, _, hn, _⟩
  · simp [shape, hz, hp, hu]
  · exact (hn (hs α)).elim

theorem root_pinned (μ : SelfDualMeasure F E ψ) (S : Splitting F E ψ)
    (hs : S = .split → ∀ α, L.galois.act α = α) (hL : L.Standard) (hf : Form L)
    {z : Lattice n} (hz : z ∈ labels L) :
    RootData.pinned.{u,v} (S.root μ (shape L z)) = (shape L z).pinned S.sign := by
  cases S with
  | split =>
    rw [shape_split hL hf (hs rfl) hz]
    simp only [Splitting.root, RootData.pinned, base, induce_self, LinearMap.id_apply]
    rfl
  | quadratic B hi η _ hη hk =>
    cases shape L z with
    | split =>
      simp only [Splitting.root, RootData.pinned, base, induce_self, LinearMap.id_apply]
      rfl
    | pair => exact pair_pinned B hi η hη hk
    | unitary =>
      simp only [Splitting.root, RootData.pinned, base, induce_self, LinearMap.id_apply]
      rfl

variable {w : weilSubgroup F E} {P : Path (Weight n)}
  {x : L.splitCenter} {c : Weight n → L.splitCenter} {A R : Path (Lattice n)} {a b : Signed n}

/-- The weight and rank-one calculations produce all comparison data.
The split centre is embedded by the actual inclusion. -/
theorem Parameter.realize (J : Parameter.{u,v} ψ w L P) (μ : SelfDualMeasure F E ψ)
    (hL : L.Standard) (hf : Form L) (hP : ClassicalWeight.Realizes L M N a b P x c)
    (hR : ClassicalFold.Realizes L M N a b A R) :
    ∃ (D : Family.{u,v} F E ψ (Weight n) (Lattice n))
      (C : PadicLift.Action (Lattice n) L.splitCenter D w),
      C.x = x ∧ C.embed = L.splitCenter.subtype ∧ C.torus = J.torus ∧
      ∀ (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
        (Φ : GeometricFrobenius F E), D.factors e ε hε μ Φ = J.factors R e ε hε μ Φ := by
  obtain ⟨piece, hrow, hcol, heven⟩ := classicalPinned J.splitting.sign
    (sign_sq J.splitting) L M N hL hf a b P x c A R hP hR J.pinned J.continuous J.basis
  let D : Family.{u,v} F E ψ (Weight n) (Lattice n) := {
    dual := P, reduced := R, pair := J.pair, cont := J.cont, opposite := J.opposite
    root := fun z => J.splitting.root μ (shape L z)
    even := fun z hz => congrArg (J.splitting.root μ) (heven z hz) }
  let C : PadicLift.Action (Lattice n) L.splitCenter D w := {
    embed := L.splitCenter.subtype
    inj := Subtype.val_injective
    x := x
    coroots := returning k a b
    lift := hP.defect_eq
    restrict := restrict L
    maps := by
      intro α hα
      change restrict L α ∈ P.returning
      rw [← hP.image]
      exact Finset.mem_image_of_mem _ hα
    weight := c
    weights := hP.weight
    torus := J.torus
    pinned := J.pinned
    cont := J.continuous
    levi := by
      intro β hβ
      rw [hP.full β hβ]
      exact J.levi β hβ
    piece := piece
    rows := hrow
    cols := by
      intro z hz
      have hl : z ∈ labels L := by
        rw [← hR.rel₁]
        exact (Finset.mem_filter.mp hz).2.1
      exact (root_pinned μ J.splitting J.split hL hf hl).trans (hcol z hz) }
  exact ⟨D, C, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

end PadicClassical

theorem padicClassical : PadicClassicalStatement := by
  intro p _ F e ε hε E ψ μ w hw Φ k n L M N hf a b P x c A R hP hR J
    K _ _ G _ _ _ _ U D D' D'' h r s t q Q Q' Q'' h₁ h₂ h₃ V _ _ π hπ
  obtain ⟨H, C, hx, hemb, ht, hfac⟩ := J.realize μ h.2.1 hf hP hR
  have hq : q.x = x := Subtype.ext (q.sum_eq.trans hP.defect_eq.symm)
  have hi : q.p.z⁻¹ = Frame.eval h C.x (-1) := by rw [q.inv_eq, hq, hx]
  have hs : Frame.eval h C.x (-1) ^ 2 = 1 := by rw [← hi, inv_pow, q.square, inv_one]
  have hres := padicLeftCocycle F e ε hε E ψ μ w hw Φ H C q.p h₁ h₂ h₃ π
    (fun y => Frame.eval h y (-1)) hi hs (by
      intro y v
      rw [ht, hemb]
      exact hπ y v)
  dsimp only at hres ⊢
  rwa [hfac] at hres

end Langlands.Endoscopy.GenericIntertwining
