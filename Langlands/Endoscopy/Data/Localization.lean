import Langlands.Endoscopy.Data.Basic

/-! # Restriction of matrix data and the global cocycle condition -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Generic Parameter
universe u v t

variable {W : Type u} [Group W] {V : Type v} [Group V]

/-- Change the Weil coordinate, keeping the matrix coordinate unchanged. -/
def overWeilMap (n : ℕ) (f : V →* W) : ComplexGL n × V →* ComplexGL n × W :=
  (MonoidHom.id (ComplexGL n)).prodMap f

private theorem kernel_set (n : ℕ) (H : Subgroup (ComplexGL n × W)) (f : V →* W) :
    {g | MonoidHom.inl (ComplexGL n) V g ∈ H.comap (overWeilMap n f)} =
      {g | MonoidHom.inl (ComplexGL n) W g ∈ H} := by
  ext g
  change (g, f 1) ∈ H ↔ (g, (1 : W)) ∈ H
  rw [map_one]

/-- The pullback of a matrix L-group along a homomorphism of Weil groups. -/
abbrev _root_.Langlands.Endoscopy.Generic.MatrixLGroup.weilPullback
    (L : MatrixLGroup W) (f : V →* W) : MatrixLGroup V where
  n := L.n
  group := L.group.comap (overWeilMap L.n f)
  connected := by
    change IsConnected {g | MonoidHom.inl (ComplexGL L.n) V g ∈
      L.group.comap (overWeilMap L.n f)}
    rw [kernel_set]
    exact L.connected

theorem dual_weilPullback (L : MatrixLGroup W) (f : V →* W) :
    (L.weilPullback f).dual = L.dual :=
  SetLike.coe_injective (kernel_set L.n L.group f)

theorem center_weilPullback (L : MatrixLGroup W) (f : V →* W) :
    center (L.weilPullback f) = center L := by
  unfold center
  rw [dual_weilPullback]

/-- Pull back a twisted matrix L-group with the same twisting matrix. -/
abbrev TwistedMatrixLGroup.weilPullback (L : TwistedMatrixLGroup W) (f : V →* W) :
    TwistedMatrixLGroup V where
  toMatrixLGroup := L.toMatrixLGroup.weilPullback f
  twist := L.twist
  twist_conj x hx := by
    change overWeilMap L.n f _ ∈ L.group
    rw [map_mul, map_mul, map_inv, show overWeilMap L.n f (L.twist, 1) =
      (L.twist, 1) from Prod.ext rfl (map_one f)]
    exact L.twist_conj _ hx
  twist_conj_inv x hx := by
    change overWeilMap L.n f _ ∈ L.group
    rw [map_mul, map_mul, map_inv, show overWeilMap L.n f (L.twist, 1) =
      (L.twist, 1) from Prod.ext rfl (map_one f)]
    exact L.twist_conj_inv _ hx

variable [TopologicalSpace W] [TopologicalSpace V]

theorem IsCocycle.weilPullback {L : MatrixLGroup W} {a : W → ComplexGL L.n}
    (ha : IsCocycle L a) (f : V →ₜ* W) :
    IsCocycle (L.weilPullback f.toMonoidHom) (a ∘ f) := by
  refine ⟨ha.1.comp f.continuous, fun v => ?_, fun x hx v => ?_⟩
  · rw [center_weilPullback]
    exact ha.2.1 _
  · simp only [Function.comp_apply, map_mul]
    exact ha.2.2 (x.1, f x.2) hx (f v)

theorem Cohomologous.weilPullback {L : MatrixLGroup W} {a b : W → ComplexGL L.n}
    (h : Cohomologous L a b) (f : V →ₜ* W) :
    Cohomologous (L.weilPullback f.toMonoidHom) (a ∘ f) (b ∘ f) := by
  obtain ⟨z,hz,e⟩ := h
  refine ⟨z, ?_, fun x hx => e (x.1, f x.2) hx⟩
  rwa [center_weilPullback]

namespace EndoscopicDatum

variable {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  (D : EndoscopicDatum L a) (f : V →ₜ* W)
  (b : V → ComplexGL L.n)
  (hb : Cohomologous (L.toMatrixLGroup.weilPullback f.toMonoidHom) b (D.cocycle ∘ f))

/-- Pull back the endoscopic subgroup. A representative `b` for the local class
may be used whenever the restriction of the actual cocycle is cohomologous to it. -/
def pullbackWith : EndoscopicDatum (L.weilPullback f.toMonoidHom) b where
  group := D.group.comap (overWeilMap L.n f.toMonoidHom)
  le := Subgroup.comap_mono D.le
  isClosed := by
    let p : (L.weilPullback f.toMonoidHom).group → L.group :=
      fun x => ⟨(x.val.1, f x.val.2), x.property⟩
    have hp : Continuous p :=
      ((continuous_subtype_val.fst).prodMk
        (f.continuous.comp continuous_subtype_val.snd)).subtype_mk _
    exact D.isClosed.preimage hp
  s := D.s
  s_mem := by
    change D.s * L.twist⁻¹ ∈ (L.toMatrixLGroup.weilPullback f.toMonoidHom).dual
    rw [dual_weilPullback]
    exact D.s_mem
  semisimple := D.semisimple
  dual_eq := by
    rw [kernel_set]
    change _ = connectedComponentIn {g | g ∈ (L.toMatrixLGroup.weilPullback f.toMonoidHom).dual ∧
      D.s * g = g * D.s} 1
    rw [dual_weilPullback]
    exact D.dual_eq
  split := by
    obtain ⟨c,hc,h⟩ := D.split
    refine ⟨((MonoidHom.fst _ _).comp (c.comp f.toMonoidHom)).prod (MonoidHom.id V),
      (hc.fst.comp f.continuous).prodMk continuous_id, fun v => ⟨?_, rfl⟩⟩
    change ((c (f v)).1, f v) ∈ D.group
    have he : ((c (f v)).1, f v) = c (f v) := Prod.ext rfl (h _).2.symm
    rw [he]
    exact (h _).1
  cocycle := D.cocycle ∘ f
  isCocycle := D.isCocycle.weilPullback f
  cohomologous := hb
  conj x hx := by
    apply Prod.ext
    · have h := congrArg Prod.fst (D.conj (x.1, f x.2) hx)
      exact h
    · simp

theorem dual_pullbackWith : (D.pullbackWith f b hb).dual = D.dual :=
  SetLike.coe_injective (kernel_set L.n D.group f.toMonoidHom)

/-- Restriction using the original representative pulled back along `f`. -/
def weilPullback : EndoscopicDatum (L.weilPullback f.toMonoidHom) (a ∘ f) :=
  D.pullbackWith f (a ∘ f) (D.cohomologous.weilPullback f)

end EndoscopicDatum

variable {ι : Type t} {Wv : ι → Type v} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]

/-- The global condition in Kottwitz–Shelstad (2.1.4a), relative to a family
of local Weil maps. The cocycle from conjugation by `s` represents the
prescribed class after restriction at each place. -/
structure GlobalEndoscopicDatum (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (f : ∀ i, Wv i →ₜ* W) where
  isCocycle : IsCocycle L.toMatrixLGroup a
  cocycle : W → ComplexGL L.n
  datum : EndoscopicDatum L cocycle
  cocycle_eq : datum.cocycle = cocycle
  locallyCohomologous : ∀ i, Cohomologous
    (L.toMatrixLGroup.weilPullback (f i).toMonoidHom) (a ∘ f i) (cocycle ∘ f i)

/-- The ordinary global datum allows an everywhere locally trivial cocycle. -/
abbrev GlobalStandardEndoscopicDatum (L : MatrixLGroup W) (f : ∀ i, Wv i →ₜ* W) :=
  GlobalEndoscopicDatum L.untwisted (1 : W → ComplexGL L.n) f

namespace GlobalEndoscopicDatum

variable {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {f : ∀ i, Wv i →ₜ* W}

/-- The stronger global coboundary condition suffices. -/
def ofDatum (ha : IsCocycle L.toMatrixLGroup a) (D : EndoscopicDatum L a)
    (f : ∀ i, Wv i →ₜ* W) : GlobalEndoscopicDatum L a f where
  isCocycle := ha
  cocycle := D.cocycle
  datum := { D with cohomologous := ⟨1, Subgroup.one_mem _, fun x _ => by simp⟩ }
  cocycle_eq := rfl
  locallyCohomologous i := D.cohomologous.weilPullback (f i)

variable (D : GlobalEndoscopicDatum L a f) (i : ι)

/-- Localization keeps the prescribed representative at each place. -/
def localize : EndoscopicDatum (L.weilPullback (f i).toMonoidHom) (a ∘ f i) :=
  D.datum.pullbackWith (f i) (a ∘ f i) (by rw [D.cocycle_eq]; exact D.locallyCohomologous i)

theorem localize_s : (D.localize i).s = D.datum.s := rfl

theorem localize_cocycle : (D.localize i).cocycle = D.cocycle ∘ f i :=
  congrArg (fun c => c ∘ f i) D.cocycle_eq

theorem localize_dual : (D.localize i).dual = D.datum.dual :=
  EndoscopicDatum.dual_pullbackWith _ _ _ _

theorem localize_ofDatum (ha : IsCocycle L.toMatrixLGroup a) (E : EndoscopicDatum L a) :
    (ofDatum ha E f).localize i = E.weilPullback (f i) := rfl

end GlobalEndoscopicDatum

/-- For ordinary data the localizations are standard local data. -/
def GlobalStandardEndoscopicDatum.localizeStandard {L : MatrixLGroup W}
    {f : ∀ i, Wv i →ₜ* W} (D : GlobalStandardEndoscopicDatum L f) (i : ι) :
    StandardEndoscopicDatum (L.weilPullback (f i).toMonoidHom) := D.localize i

end Langlands.Endoscopy.Data
