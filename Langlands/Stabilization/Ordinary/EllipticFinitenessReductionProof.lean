import Langlands.Stabilization.Ordinary.EllipticConfigurations
import Langlands.Stabilization.Ordinary.EllipticFinitenessReduction
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Proof of the reduction of the finiteness of `E_ell(G,V)` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.EllipticTorus

open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Stabilization.StandardModel
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

/-! ### A torus frame of the dual group -/

section Frame

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic.DualRealization

local notation "K" => AlgebraicClosure F

/-- The dual group `Ĝ` has a torus frame: the image of a dual torus embedding of the dual
model of `G*`, for a maximal torus of a pinning of `G*`. -/
theorem exists_torusFrame (S : Setting F) : Nonempty (TorusFrame S) := by
  have hqs := S.twist.quasiSplit
  have hG := hqs.isConnectedReductive
  have : IsAffineHom S.twist.star.G.X.hom := hG.isAffineHom
  have : Smooth S.twist.star.G.X.hom := hG.smooth
  obtain ⟨d, hd, -⟩ := exists_basedPinning hqs
  have hdual := S.dualModel.isDual (choiceOfTorus hG d.torus d.inclusion hd)
  obtain ⟨p, w, hp⟩ := hdual.2.2.1
  have : Module.Free ℤ ((choiceOfTorus hG d.torus d.inclusion hd).lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).1
  have : Module.Finite ℤ ((choiceOfTorus hG d.torus d.inclusion hd).lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).2
  obtain ⟨r, p', a, h⟩ := isMatrixTorus_range (Module.finBasis ℤ _) _ p w hp
  refine ⟨⟨r, _, p', a, h, ?_, ?_⟩⟩
  · rw [S.dual_eq_galois]
    exact hdual.2.1
  · rw [S.dual_eq_galois]
    exact hdual.2.2.2.1

end Frame

theorem algebraic_dual (S : Setting F) : Algebraic S.dual := by
  rw [S.dual_eq_galois]
  exact S.dualModel.algebraic

theorem isConnected_dual (S : Setting F) : IsConnected (S.dual : Set (ComplexGL S.L.n)) := by
  rw [S.dual_eq_galois]
  exact S.galoisL.connected

/-- The torus of a frame is a maximal torus of `Ĝ`. -/
theorem TorusFrame.isMaximal (Θ : TorusFrame S) : IsMaximalMatrixTorus S.dual Θ.T :=
  ⟨⟨Θ.r, Θ.p, Θ.a, Θ.torus⟩, Θ.le, fun _ hU hTU hUG =>
    le_antisymm (fun _ hu => Θ.mem_T_of_commute (hUG hu) fun _ ht =>
      Elliptic.DualRealization.IsMatrixTorus.mul_comm hU (hTU ht) hu) hTU⟩

/-- A semisimple element of `Ĝ` is conjugate under `Ĝ` into the torus of a frame. -/
theorem exists_conj_mem (hconj : MatrixMaximalTorusConjugacyStatement)
    (hss : MatrixSemisimpleMaximalTorusStatement) (Θ : TorusFrame S) {g : ComplexGL S.L.n}
    (hg : g ∈ S.dual) (hs : Module.End.IsSemisimple (Matrix.toLin' g.val)) :
    ∃ x ∈ S.dual, x * g * x⁻¹ ∈ Θ.T := by
  obtain ⟨T', hT', hgT'⟩ := hss S.dual (algebraic_dual S) (isConnected_dual S) g hg hs
  obtain ⟨x, hx, hxT⟩ :=
    hconj S.dual (algebraic_dual S) (isConnected_dual S) T' Θ.T hT' Θ.isMaximal
  exact ⟨x, hx, (hxT g).1 hgT'⟩

/-! ### Conjugation -/

/-- Conjugation `g ↦ x g x⁻¹` as a homeomorphism of `GL_n(ℂ)`. -/
def conjHomeomorph {n : ℕ} (x : ComplexGL n) : ComplexGL n ≃ₜ ComplexGL n :=
  (Homeomorph.mulLeft x).trans (Homeomorph.mulRight x⁻¹)

theorem conjHomeomorph_apply {n : ℕ} (x g : ComplexGL n) :
    conjHomeomorph x g = x * g * x⁻¹ := rfl

theorem image_conjHomeomorph {n : ℕ} (x : ComplexGL n) (A : Set (ComplexGL n)) :
    conjHomeomorph x '' A = {g | x⁻¹ * g * x ∈ A} := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    show x⁻¹ * (x * a * x⁻¹) * x ∈ A
    have e : x⁻¹ * (x * a * x⁻¹) * x = a := by group
    rw [e]
    exact ha
  · intro hg
    refine ⟨x⁻¹ * g * x, hg, ?_⟩
    show x * (x⁻¹ * g * x) * x⁻¹ = g
    group

theorem image_connectedComponentIn_conj {n : ℕ} (x : ComplexGL n) {A : Set (ComplexGL n)}
    (h1 : (1 : ComplexGL n) ∈ A) :
    conjHomeomorph x '' connectedComponentIn A 1 =
      connectedComponentIn (conjHomeomorph x '' A) 1 := by
  rw [(conjHomeomorph x).image_connectedComponentIn h1]
  congr 1
  show x * 1 * x⁻¹ = 1
  group

/-- The conjugate `x 𝒢 x⁻¹` of a subgroup of `GL_n(ℂ) × W` by `x ∈ GL_n(ℂ)`. -/
abbrev conjGroup (x : ComplexGL S.L.n) (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) :
    Subgroup (ComplexGL S.L.n × S.W) :=
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.n) S.W x) • 𝒢

theorem mem_conjGroup {x : ComplexGL S.L.n} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
    {u : ComplexGL S.L.n × S.W} : u ∈ conjGroup x 𝒢 ↔ (x⁻¹ * u.1 * x, u.2) ∈ 𝒢 := by
  show u ∈ ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.n) S.W x) • 𝒢 ↔ _
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  have e : (MonoidHom.inl (ComplexGL S.L.n) S.W x)⁻¹ * u * MonoidHom.inl (ComplexGL S.L.n) S.W x =
      (x⁻¹ * u.1 * x, u.2) := by
    ext
    · simp [mul_assoc]
    · simp
  rw [e]

theorem conj_mem_conjGroup {x : ComplexGL S.L.n} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
    {g : ComplexGL S.L.n} {w : S.W} (h : (g, w) ∈ 𝒢) : (x * g * x⁻¹, w) ∈ conjGroup x 𝒢 := by
  rw [mem_conjGroup]
  have e : x⁻¹ * (x * g * x⁻¹, w).1 * x = g := by
    show x⁻¹ * (x * g * x⁻¹) * x = g
    group
  rw [e]
  exact h

theorem conj_mem_conjGroup' {x : ComplexGL S.L.n} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
    {v : ComplexGL S.L.n × S.W} (hv : v ∈ 𝒢) :
    MonoidHom.inl (ComplexGL S.L.n) S.W x * v * (MonoidHom.inl (ComplexGL S.L.n) S.W x)⁻¹ ∈
      conjGroup x 𝒢 := by
  have hm := Subgroup.smul_mem_pointwise_smul v
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.n) S.W x)) 𝒢 hv
  rwa [ConjAct.toConjAct_smul] at hm

theorem mem_dualOf_conjGroup {x g : ComplexGL S.L.n} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)} :
    g ∈ dualOf (conjGroup x 𝒢) ↔ x⁻¹ * g * x ∈ dualOf 𝒢 :=
  mem_conjGroup

theorem coe_dualOf_conjGroup (x : ComplexGL S.L.n) (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) :
    (dualOf (conjGroup x 𝒢) : Set (ComplexGL S.L.n)) =
      conjHomeomorph x '' (dualOf 𝒢 : Set (ComplexGL S.L.n)) := by
  rw [image_conjHomeomorph]
  ext g
  exact mem_dualOf_conjGroup

theorem center_conj {W : Type*} [Group W] {L : MatrixLGroup W} {x z : ComplexGL L.n}
    (hz : z ∈ center L) (hx : x ∈ L.dual) : x * z * x⁻¹ = z := by
  have hc : x * z = z * x := Subgroup.mem_centralizer_iff.mp hz.2 x hx
  rw [hc, mul_inv_cancel_right]

theorem conj_mul_conj_inv {W : Type*} [Group W] {L : MatrixLGroup W}
    {x₁ x₂ s₁ s₂ z : ComplexGL L.n} (hx₂ : x₂ ∈ L.dual) (hz : z ∈ center L)
    (hs : x₁ * s₁ * x₁⁻¹ = z * (x₂ * s₂ * x₂⁻¹)) :
    x₂⁻¹ * x₁ * s₁ * (x₂⁻¹ * x₁)⁻¹ = z * s₂ := by
  have hz' : x₂⁻¹ * z * x₂⁻¹⁻¹ = z := center_conj hz (L.dual.inv_mem hx₂)
  rw [inv_inv] at hz'
  calc x₂⁻¹ * x₁ * s₁ * (x₂⁻¹ * x₁)⁻¹ = x₂⁻¹ * (x₁ * s₁ * x₁⁻¹) * x₂ := by group
    _ = x₂⁻¹ * z * x₂ * s₂ := by rw [hs]; group
    _ = z * s₂ := by rw [hz']

theorem mul_conj_mul_inv_mem {W : Type*} [Group W] {L : MatrixLGroup W} {s a u : ComplexGL L.n}
    (h : s * u * s⁻¹ = a * u) (ha : a ∈ center L) : s * u * s⁻¹ * u⁻¹ ∈ center L := by
  rw [h, mul_inv_cancel_right]
  exact ha

theorem image_conj_centSet {x s : ComplexGL S.L.n} (hx : x ∈ S.dual) :
    conjHomeomorph x '' {g | g ∈ S.dual ∧ s * g = g * s} =
      {g | g ∈ S.dual ∧ x * s * x⁻¹ * g = g * (x * s * x⁻¹)} := by
  rw [image_conjHomeomorph]
  ext g
  show (x⁻¹ * g * x ∈ S.dual ∧ s * (x⁻¹ * g * x) = x⁻¹ * g * x * s) ↔
    (g ∈ S.dual ∧ x * s * x⁻¹ * g = g * (x * s * x⁻¹))
  have hmem : x⁻¹ * g * x ∈ S.dual ↔ g ∈ S.dual := by
    constructor
    · intro h
      have h' := S.dual.mul_mem (S.dual.mul_mem hx h) (S.dual.inv_mem hx)
      have e : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
      rwa [e] at h'
    · intro h
      exact S.dual.mul_mem (S.dual.mul_mem (S.dual.inv_mem hx) h) hx
  rw [hmem]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · calc x * s * x⁻¹ * g = x * (s * (x⁻¹ * g * x)) * x⁻¹ := by group
      _ = x * ((x⁻¹ * g * x) * s) * x⁻¹ := by rw [h]
      _ = g * (x * s * x⁻¹) := by group
  · calc s * (x⁻¹ * g * x) = x⁻¹ * (x * s * x⁻¹ * g) * x := by group
      _ = x⁻¹ * (g * (x * s * x⁻¹)) * x := by rw [h]
      _ = x⁻¹ * g * x * s := by group

theorem centralSet_conj_subset (x : ComplexGL S.L.n) (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) :
    {h | h ∈ dualOf (conjGroup x 𝒢) ∧ ∀ u ∈ conjGroup x 𝒢,
        MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} ⊆
      conjHomeomorph x '' {h | h ∈ dualOf 𝒢 ∧ ∀ u ∈ 𝒢,
        MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} := by
  rw [image_conjHomeomorph]
  rintro g ⟨hg, hgc⟩
  refine ⟨mem_dualOf_conjGroup.1 hg, fun v hv => ?_⟩
  have hgv := hgc _ (conj_mem_conjGroup' hv)
  rw [map_mul, map_mul, map_inv]
  set X := MonoidHom.inl (ComplexGL S.L.n) S.W x
  set G := MonoidHom.inl (ComplexGL S.L.n) S.W g
  calc X⁻¹ * G * X * v = X⁻¹ * (G * (X * v * X⁻¹)) * X := by group
    _ = X⁻¹ * ((X * v * X⁻¹) * G) * X := by rw [hgv]
    _ = v * (X⁻¹ * G * X) := by group

/-- Conjugating a pre-configuration by an element of `Ĝ` gives a pre-configuration. -/
theorem IsPreConfig.conj {V : Finset (Place F)} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
    {s : ComplexGL S.L.n} {σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}
    (hP : IsPreConfig V 𝒢 s σ) {x : ComplexGL S.L.n} (hx : x ∈ S.dual) :
    IsPreConfig V (conjGroup x 𝒢) (x * s * x⁻¹) σ := by
  have hX : MonoidHom.inl (ComplexGL S.L.n) S.W x ∈ S.L.group := hx
  refine
    { le := ?_, dual_eq := ?_, algebraic := ?_, connected := ?_, split := ?_, cocycle := ?_,
      elliptic := ?_, continuous := hP.continuous, fibre := ?_, unramified := ?_ }
  · intro u hu
    rw [mem_conjGroup] at hu
    have h := S.L.group.mul_mem (S.L.group.mul_mem hX (hP.le hu)) (S.L.group.inv_mem hX)
    convert h using 1
    ext
    · simp [mul_assoc]
    · simp
  · have h1 : (1 : ComplexGL S.L.n) ∈ {g | g ∈ S.dual ∧ s * g = g * s} :=
      ⟨S.dual.one_mem, by rw [one_mul, mul_one]⟩
    rw [coe_dualOf_conjGroup, hP.dual_eq, image_connectedComponentIn_conj x h1,
      image_conj_centSet hx]
  · have e : dualOf (conjGroup x 𝒢) = (dualOf 𝒢).map (MulAut.conj x).toMonoidHom := by
      ext g
      rw [mem_map_conj]
      exact mem_dualOf_conjGroup
    rw [e]
    exact Algebraic.map_conj hP.algebraic x
  · rw [coe_dualOf_conjGroup]
    exact hP.connected.image _ (conjHomeomorph x).continuous.continuousOn
  · intro w
    obtain ⟨g, hg⟩ := hP.split w
    exact ⟨x * g * x⁻¹, conj_mem_conjGroup hg⟩
  · intro u hu
    rw [mem_conjGroup] at hu
    have hz := hP.cocycle _ hu
    dsimp only at hz
    have e : x * s * x⁻¹ * u.1 * (x * s * x⁻¹)⁻¹ * u.1⁻¹ =
        x * (s * (x⁻¹ * u.1 * x) * s⁻¹ * (x⁻¹ * u.1 * x)⁻¹) * x⁻¹ := by group
    rw [e, center_conj hz hx]
    exact hz
  · intro k hk
    have h1 : (1 : ComplexGL S.L.n) ∈ {h | h ∈ dualOf 𝒢 ∧ ∀ u ∈ 𝒢,
        MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} :=
      ⟨(dualOf 𝒢).one_mem, fun u _ => by rw [map_one, one_mul, mul_one]⟩
    have hk' : k ∈ conjHomeomorph x '' connectedComponentIn {h | h ∈ dualOf 𝒢 ∧ ∀ u ∈ 𝒢,
        MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} 1 := by
      rw [image_connectedComponentIn_conj x h1]
      exact connectedComponentIn_mono 1 (centralSet_conj_subset x 𝒢) hk
    rw [image_conjHomeomorph] at hk'
    have hz := hP.elliptic hk'
    have e : k = x * (x⁻¹ * k * x) * x⁻¹ := by group
    rw [e, center_conj hz hx]
    exact hz
  · intro w hw
    obtain ⟨g, hg, hc⟩ := hP.fibre w hw
    refine ⟨x * g * x⁻¹, conj_mem_conjGroup hg, fun y hy => ?_⟩
    have hy' := hc _ (mem_dualOf_conjGroup.1 hy)
    calc x * g * x⁻¹ * y * (x * g * x⁻¹)⁻¹ = x * (g * (x⁻¹ * y * x) * g⁻¹) * x⁻¹ := by group
      _ = y := by rw [hy']; group
  · intro v hv w hw
    obtain ⟨g, hg, hc⟩ := hP.unramified v hv w hw
    refine ⟨x * g * x⁻¹, conj_mem_conjGroup hg, fun y hy => ?_⟩
    have hy' := hc _ (mem_dualOf_conjGroup.1 hy)
    calc x * g * x⁻¹ * y * (x * g * x⁻¹)⁻¹ = x * (g * (x⁻¹ * y * x) * g⁻¹) * x⁻¹ := by group
      _ = y := by rw [hy']; group

/-! ### The configuration of an elliptic datum -/

theorem exists_mem_group (E : S.Datum) (w : S.W) :
    ∃ g : ComplexGL S.L.n, (g, w) ∈ E.datum.group := by
  obtain ⟨c, -, hc⟩ := E.datum.split
  refine ⟨(c w).1, ?_⟩
  have h := (hc w).1
  rwa [show c w = ((c w).1, w) from Prod.ext rfl (hc w).2] at h

/-- An elliptic datum unramified outside `V` with a realization, together with a continuous
section of the Galois form of the realization, is a pre-configuration. -/
theorem isPreConfig_of_datum {V : Finset (Place F)} {E : S.Datum}
    (hE : S.IsEllipticOutside V E) (R : Realization E)
    {σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n} (hσc : Continuous σ)
    (hσ : ∀ γ, (σ γ, γ) ∈ R.galoisGroup) : IsPreConfig V E.datum.group E.datum.s σ where
  le := E.datum.le
  dual_eq := E.datum.dual_eq
  algebraic := by
    have h : Algebraic R.galoisL.dual := R.dualModel.algebraic
    rw [R.dual_eq] at h
    exact h
  connected := by
    have h : IsConnected (R.galoisL.dual : Set (ComplexGL S.L.n)) := R.connected
    rw [R.dual_eq] at h
    exact h
  split w := exists_mem_group E w
  cocycle u hu := mul_conj_mul_inv_mem (L := S.L) (s := E.datum.s) (u := u.1)
    (a := E.datum.cocycle u.2) (congrArg Prod.fst (E.datum.conj u hu)) (E.datum.isCocycle.2.1 u.2)
  elliptic := hE.2.1
  continuous := hσc
  fibre w hw := by
    obtain ⟨g₀, hmem⟩ := exists_mem_group E w
    obtain ⟨g, hg, h, hh, hgh⟩ := R.outer _ hmem
    dsimp only at hg hgh
    have h1 : ((1 : ComplexGL S.L.n), S.projection w) ∈ R.galoisGroup := by
      have h2 := hσ (S.projection w)
      rwa [hw] at h2
    have hgd : g ∈ E.datum.dual := by
      have h2 := R.galoisGroup.mul_mem hg (R.galoisGroup.inv_mem h1)
      have h3 : g ∈ R.galoisL.dual := by
        show (g, (1 : Field.absoluteGaloisGroup F)) ∈ R.galoisGroup
        simpa using h2
      rwa [R.dual_eq] at h3
    have hgh' : g * h ∈ E.datum.dual := E.datum.dual.mul_mem hgd hh
    refine ⟨(g * h)⁻¹ * g₀, ?_, fun y hy => ?_⟩
    · have e : ((g * h)⁻¹ * g₀, w) =
          MonoidHom.inl (ComplexGL S.L.n) S.W (g * h)⁻¹ * (g₀, w) := by
        ext
        · simp
        · simp
      rw [e]
      exact E.datum.group.mul_mem (E.datum.dual.inv_mem hgh') hmem
    · calc (g * h)⁻¹ * g₀ * y * ((g * h)⁻¹ * g₀)⁻¹ =
            (g * h)⁻¹ * (g₀ * y * g₀⁻¹) * (g * h) := by group
        _ = y := by rw [hgh y hy]; group
  unramified := hE.2.2

/-- Every elliptic datum unramified outside `V` with a realization is conjugate under `Ĝ` to a
configuration around the torus of a given frame. -/
theorem exists_isConfig (hconj : MatrixMaximalTorusConjugacyStatement)
    (hss : MatrixSemisimpleMaximalTorusStatement) (Θ : TorusFrame S) {V : Finset (Place F)}
    {E : S.Datum} (hE : S.IsEllipticOutside V E) (R : Realization E) :
    ∃ x : ComplexGL S.L.untwisted.n, x ∈ S.dual ∧
      ∃ σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n,
        IsConfig Θ V (conjGroup x E.datum.group) (x * E.datum.s * x⁻¹) σ := by
  obtain ⟨σ, hσc, hσ⟩ := R.dualModel.section_exists
  have hs : E.datum.s ∈ S.dual := by
    have h : E.datum.s * (1 : ComplexGL S.L.untwisted.n)⁻¹ ∈ S.L.untwisted.dual :=
      E.datum.s_mem
    rw [inv_one, mul_one] at h
    exact h
  obtain ⟨x, hx, hxT⟩ := exists_conj_mem hconj hss Θ hs E.datum.semisimple
  exact ⟨x, hx, σ, { (isPreConfig_of_datum hE R hσc hσ).conj hx with s_mem := hxT }⟩

end EllipticTorus

open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Parameter
open Langlands.Stabilization.StandardModel EllipticTorus

open scoped Pointwise in
/-- The finiteness of `E_ell(G,V)` follows from the conjugacy of maximal tori, the existence of
maximal tori through semisimple elements, and the Hermite–Minkowski finiteness statement. -/
theorem ellipticFinitenessReduction : EllipticFinitenessReductionStatement := by
  intro hconj hss hHM F _ _ S V _ hD
  obtain ⟨Θ⟩ := exists_torusFrame S
  have key : ∀ c : S.EellOutside V, ∃ (E : S.Datum) (hE : S.IsEllipticOutside V E)
      (x : ComplexGL S.L.untwisted.n) (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n),
      c = Setting.ClassesWith.mk E hE ∧ x ∈ S.dual ∧
        IsConfig Θ V (conjGroup x E.datum.group) (x * E.datum.s * x⁻¹) σ := by
    intro c
    induction c using Quotient.inductionOn with
    | h D =>
      obtain ⟨D, hD⟩ := D
      obtain ⟨E, hDE, R, -⟩ := hD.1
      have hE := hD.of_equivalent hDE
      obtain ⟨x, hx, σ, hC⟩ := exists_isConfig hconj hss Θ hE R
      exact ⟨E, hE, x, σ, Quotient.sound hDE, hx, hC⟩
  choose E hE x σ hc hx hC using key
  have : Finite {y | ∃ 𝒢 s σ, IsConfig Θ V 𝒢 s σ ∧ invariant Θ 𝒢 s σ = y} :=
    (finite_invariants hconj hHM hD Θ).to_subtype
  refine Finite.of_injective (fun c => (⟨invariant Θ (conjGroup (x c) (E c).datum.group)
      (x c * (E c).datum.s * (x c)⁻¹) (σ c), _, _, _, hC c, rfl⟩ :
        {y | ∃ 𝒢 s σ, IsConfig Θ V 𝒢 s σ ∧ invariant Θ 𝒢 s σ = y})) fun c₁ c₂ h => ?_
  obtain ⟨hG, z, hz, hs⟩ := (hC c₁).eq_of_invariant_eq hconj (hC c₂) (congrArg Subtype.val h)
  rw [hc c₁, hc c₂]
  refine Quotient.sound ⟨(x c₂)⁻¹ * x c₁, S.dual.mul_mem (S.dual.inv_mem (hx c₂)) (hx c₁), ?_,
    z, hz, ?_⟩
  · have hG' : ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W (x c₁)) •
        (E c₁).datum.group =
        ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W (x c₂)) •
          (E c₂).datum.group := hG
    rw [map_mul, map_mul, map_inv, map_inv, mul_smul, hG', ← mul_smul, inv_mul_cancel,
      one_smul]
  · exact conj_mul_conj_inv (L := S.L.untwisted.toMatrixLGroup) (hx c₂) hz hs

end Langlands.Stabilization.Ordinary
