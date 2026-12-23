import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup
import Langlands.LinearAlgebra.RootDatumEllipticDescent
import Langlands.Ngo.Local.ImageDualProof
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Pinned dual groups of quasi-split groups as L-group splittings

For a group with an `F`-splitting `d`, the Galois action on the based root datum preserves the
base. A pinned dual group of the root datum of `d`, with a pinned Weil section, then gives the
data `TransferFactor.IsLGroupSplitting` of Langlands–Shelstad §1.2: the Weyl correction in the
action of the section on the dual torus is trivial.

`IsPinnedSplitting` says that matrix splitting data come from a pinned dual group, and
`Data.EndoscopicDatum.matrixLGroup` views the group `𝓗` of an endoscopic datum as a matrix
L-group, so that the same results apply on the endoscopic side.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

universe u v w z

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

/-- A character with values in `ℂ^×` detects a nonzero element of an abelian group, also one of
infinite order. -/
theorem exists_dualPoint_ne_one {C : Type z} [AddCommGroup C] {c : C} (hc : c ≠ 0) :
    ∃ χ : Multiplicative C →* ℂˣ, χ (ofAdd c) ≠ 1 := by
  let H := AddSubgroup.zmultiples c
  let g : Multiplicative H := ofAdd ⟨c, AddSubgroup.mem_zmultiples c⟩
  have hg : g ≠ 1 := fun h => hc (congrArg (fun y : Multiplicative H => y.toAdd.val) h)
  have hgen (x : Multiplicative H) : x ∈ Subgroup.zpowers g := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp x.toAdd.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg ofAdd (Subtype.ext hn)⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hg)
  have : NeZero (p : ℂ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ p
  have hu := hζ.isUnit_unit hp.ne_zero
  have hdiv := hu.eq_orderOf.symm.dvd.trans hd
  let κ := monoidHomOfForallMemZpowers hgen hdiv
  obtain ⟨χ, hχ⟩ := ((Langlands.Ngo.Local.imageDual H.subtype).2.2 ℂ κ).mp (by
    intro x hx
    rw [show x = 0 from Subtype.ext hx, ofAdd_zero, map_one])
  refine ⟨χ, ?_⟩
  change (χ.comp H.subtype.toMultiplicative) g ≠ 1
  rw [hχ]
  simpa only [κ, monoidHomOfForallMemZpowers_apply_gen] using hu.ne_one hp.one_lt

/-- Characters with values in `ℂ^×` separate the points of an abelian group. -/
theorem eq_of_forall_dualPoint_eq {C : Type z} [AddCommGroup C] {c c' : C}
    (h : ∀ χ : Multiplicative C →* ℂˣ, χ (ofAdd c) = χ (ofAdd c')) : c = c' := by
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_dualPoint_ne_one (sub_ne_zero.mpr hne)
  apply hχ
  rw [ofAdd_sub, map_div, h χ, div_self']

section Weyl

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {j : SplitDual F K T →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
  {s : W → ComplexGL n}

/-- If `s w` carries `x_i` to `x_{i'}` and acts on the torus by `A`, then `A` carries the
character of `α_{i'}^∨` to that of `α_i^∨`. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsDualSplitting.dualPoint_coroot_eq
    (hs : IsDualSplitting grp P b j x s) {w : W}
    {A : SplitDual F K T → SplitDual F K T} (hA : ∀ t, s w * j t * (s w)⁻¹ = j (A t))
    {i i' : I} (hi : i ∈ b.support) (hi' : i' ∈ b.support)
    (hx : ∀ c, s w * x i c * (s w)⁻¹ = x i' c) (t : SplitDual F K T) :
    A t (ofAdd (P.coroot i')) = t (ofAdd (P.coroot i)) := by
  have hconj : ∀ g a e : ComplexGL n,
      g * (a * e * a⁻¹) * g⁻¹ = (g * a * g⁻¹) * (g * e * g⁻¹) * (g * a * g⁻¹)⁻¹ := by
    intro g a e
    group
  have h1 := congrArg (fun m => s w * m * (s w)⁻¹) ((hs.root_hom i hi).2 t (ofAdd 1))
  rw [hconj, hA, hx, hx, (hs.root_hom i' hi').2 (A t) (ofAdd 1)] at h1
  have h2 := hs.root_injective i' hi' h1
  simp only [toAdd_ofAdd, mul_one, EmbeddingLike.apply_eq_iff_eq] at h2
  exact Units.ext h2

/-- A Weyl correction compatible with a Γ-splitting is trivial when the Galois action permutes
the simple coroots: `s w` permutes the simple root homomorphisms, so the correction preserves
the base, and a Weyl element preserving a base is `1`. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsDualSplitting.weyl_eq_one [hfin : Finite I]
    [hred : P.IsReduced] [TopologicalSpace W]
    {q : W →ₜ* (K ≃ₐ[F] K)} (hs : IsDualSplitting grp P b j x s) {w : W} {ω : P.weylGroup}
    (hω : ∀ t, s w * j t * (s w)⁻¹ =
      j (weylOnDual P ω⁻¹ (Cover.dualAct (torusAction F K T) (q w) t)))
    (hσ : ∀ k ∈ b.support, ∃ i ∈ b.support,
      torusAction F K T (q w)⁻¹ (P.coroot k) = P.coroot i) :
    ω = 1 := by
  set e := (ω⁻¹ : P.weylGroup).val.indexEquiv with he
  have hmaps : ∀ k ∈ b.support, e k ∈ b.support := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := hσ k hk
    obtain ⟨i', hi', hx⟩ := hs.section_root w i hi
    have h1 : torusAction F K T (q w)⁻¹
        ((ω⁻¹ : P.weylGroup).val.toHom.coweightMap (P.coroot i')) = P.coroot i := by
      apply eq_of_forall_dualPoint_eq
      intro t
      exact hs.dualPoint_coroot_eq hω hi hi' hx t
    rw [← hki] at h1
    have h2 : (ω⁻¹ : P.weylGroup).val.toHom.coweightMap (P.coroot i') = P.coroot k := by
      have hinv : ∀ y, torusAction F K T (q w) (torusAction F K T (q w)⁻¹ y) = y := by
        intro y
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have h3 := congrArg (torusAction F K T (q w)) h1
      rwa [hinv, hinv] at h3
    rw [RootPairing.Hom.coroot_coweightMap_apply] at h2
    have h4 := P.coroot.injective h2
    rw [← h4]
    change e ((ω⁻¹ : P.weylGroup).val.toHom.indexEquiv.symm i') ∈ b.support
    rw [he, Equiv.apply_symm_apply]
    exact hi'
  have hbased : (ω⁻¹ : P.weylGroup).val ∈ basedAutomorphisms P b := by
    intro k
    refine ⟨hmaps k, fun hk => ?_⟩
    let f : b.support → b.support := fun a => ⟨e a, hmaps a a.property⟩
    have hf : Function.Injective f := fun a a' h =>
      Subtype.ext (e.injective (congrArg Subtype.val h))
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hf) ⟨e k, hk⟩
    have hak : (a : I) = k := e.injective (congrArg Subtype.val ha)
    rw [← hak]
    exact a.property
  have h1 := Langlands.LinearAlgebra.RootDatumEllipticDescent.weyl_eq_one_of_mem_based b _ hbased
  exact inv_eq_one.mp h1

end Weyl

section EndoscopicLGroup

/-- The subgroup `𝓗 = D.group` of an endoscopic datum, as a matrix L-group in the same `GL_n`.
Its connectedness is that of `𝓗 ∩ Ĝ`, the identity component of the centralizer of `s̃`. -/
def _root_.Langlands.Endoscopy.Data.EndoscopicDatum.matrixLGroup {W : Type w} [Group W]
    [TopologicalSpace W]
    {L : Data.TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : Data.EndoscopicDatum L a) :
    MatrixLGroup W where
  n := L.n
  group := D.group
  connected := by
    change IsConnected {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
    rw [D.dual_eq]
    exact isConnected_connectedComponentIn_iff.mpr ⟨L.dual.one_mem, by rw [mul_one, one_mul]⟩

@[simp]
theorem _root_.Langlands.Endoscopy.Data.EndoscopicDatum.matrixLGroup_n {W : Type w} [Group W]
    [TopologicalSpace W]
    {L : Data.TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : Data.EndoscopicDatum L a) :
    D.matrixLGroup.n = L.n :=
  rfl

@[simp]
theorem _root_.Langlands.Endoscopy.Data.EndoscopicDatum.matrixLGroup_group {W : Type w} [Group W]
    [TopologicalSpace W]
    {L : Data.TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : Data.EndoscopicDatum L a) :
    D.matrixLGroup.group = D.group :=
  rfl

end EndoscopicLGroup

/-- Matrix data `(j, x, s)` of the matrix L-group `L` come from a genuine pinned dual group: some
pinned dual group `D` of `(P, b)` in `L` has `s` as pinned Weil section and `j`, `x` as its
torus and simple root embeddings. -/
def IsPinnedSplitting {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
    (P : SplitPairing F K T I) (b : P.Base) {W : Type w} [Group W] [TopologicalSpace W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n) : Prop :=
  ∃ D : PinnedDualGroup P b L,
    IsPinnedWeilSection P b L q D s ∧ D.torusEmbedding = j ∧ D.rootEmbedding = x

section LSplitting

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F K G}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {L : MatrixLGroup W}

/-- For an `F`-splitting `d`, the Galois action on `Y` permutes the simple coroots. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsRationalSplitting.coroot_mem
    (hrat : IsRationalSplitting d) (σ : K ≃ₐ[F] K)
    {k : d.toSplitPinning.rootIndex} (hk : k ∈ d.toSplitPinning.base.support) :
    ∃ i ∈ d.toSplitPinning.base.support,
      torusAction F K d.torus σ⁻¹ (d.toSplitPinning.rootDatum.coroot k) =
        d.toSplitPinning.rootDatum.coroot i := by
  refine ⟨(d.galoisAction σ).indexEquiv.symm k, ?_, ?_⟩
  · rw [hrat.1 σ, Equiv.apply_symm_apply]
    exact hk
  · exact RootPairing.Hom.coroot_coweightMap_apply _ _ k (d.galoisAction σ).toHom

/-- A pinned realization of the root datum of an `F`-splitting `d` is an L-group splitting
in the sense of Langlands–Shelstad §1.2. -/
theorem PinnedDualGroup.isLGroupSplitting_of_isPinnedRealization
    (hrat : IsRationalSplitting d)
    {j : SplitDual F K d.torus →* ComplexGL L.n}
    {x : d.rootIndex → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
    (h : IsPinnedRealization d.toSplitPinning.rootDatum d.toSplitPinning.base q L j x s) :
    IsLGroupSplitting L.group d q.toMonoidHom j x s := by
  have htorus : ∀ w t, s w * j t * (s w)⁻¹ =
      j (TransferFactor.dualAct q.toMonoidHom
        (cocharacterLattice.galoisRepresentation F K d.torus) w t) := by
    intro w t
    obtain ⟨ω, hω⟩ := h.stable w
    have h1 : ω = 1 :=
      h.splitting.weyl_eq_one (hfin := d.finiteRootIndex) (hred := d.isReduced) hω
        fun k hk => hrat.coroot_mem (q w) hk
    subst h1
    rw [hω, inv_one]
    exact congrArg j (MonoidHom.ext fun y => rfl)
  exact ⟨⟨hrat, h.splitting.torus_mem, h.splitting.injective, h.splitting.centralizer_le,
    h.splitting.roots_eq, h.splitting.root_hom, h.splitting.root_injective,
    fun w => ⟨s w, h.splitting.section_mem w, htorus w, h.splitting.section_root w⟩⟩,
    h.splitting, htorus⟩

/-- The separately stated inputs make a pinned dual group of the root datum of an `F`-splitting,
with a pinned Weil section, an L-group splitting (Langlands–Shelstad §1.2). -/
theorem PinnedDualGroup.isLGroupSplitting
    (hC : PinnedDualGroup.CentralizerStatement.{u, u, w})
    (hR : PinnedDualGroup.RootsStatement.{u, u, w})
    (hE : PinnedDualGroup.SimpleTitsExistsStatement.{u, u, w})
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, w})
    (hB : PinnedDualGroup.BraidStatement.{u, u, w})
    (hT : PinnedDualGroup.ContinuityStatement.{u, u, w})
    (hW : PinnedDualGroup.WeilSectionStatement.{u, u, w})
    (hrat : IsRationalSplitting d)
    (D : PinnedDualGroup d.toSplitPinning.rootDatum d.toSplitPinning.base L)
    {s : W → ComplexGL L.n}
    (hs : IsPinnedWeilSection d.toSplitPinning.rootDatum d.toSplitPinning.base L q D s) :
    IsLGroupSplitting L.group d q.toMonoidHom D.torusEmbedding D.rootEmbedding s :=
  PinnedDualGroup.isLGroupSplitting_of_isPinnedRealization hrat
    (PinnedDualGroup.isPinnedRealization hC hR hE hU hB hT hW D hs)

/-- Matrix data coming from a pinned dual group of the root datum of an `F`-splitting form an
L-group splitting, given the separately stated inputs. -/
theorem IsPinnedSplitting.isLGroupSplitting
    (hC : PinnedDualGroup.CentralizerStatement.{u, u, w})
    (hR : PinnedDualGroup.RootsStatement.{u, u, w})
    (hE : PinnedDualGroup.SimpleTitsExistsStatement.{u, u, w})
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, w})
    (hB : PinnedDualGroup.BraidStatement.{u, u, w})
    (hT : PinnedDualGroup.ContinuityStatement.{u, u, w})
    (hW : PinnedDualGroup.WeilSectionStatement.{u, u, w})
    (hrat : IsRationalSplitting d)
    {j : SplitDual F K d.torus →* ComplexGL L.n}
    {x : d.rootIndex → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
    (h : IsPinnedSplitting d.toSplitPinning.rootDatum d.toSplitPinning.base q L j x s) :
    IsLGroupSplitting L.group d q.toMonoidHom j x s := by
  obtain ⟨D, hs, rfl, rfl⟩ := h
  exact PinnedDualGroup.isLGroupSplitting hC hR hE hU hB hT hW hrat D hs

end LSplitting

end Langlands.Endoscopy.Cover
