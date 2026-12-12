import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

/-! # Cyclic norms in similitude Levi block coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.GeneralLinear Langlands.Shimura

open private matrixUnitCoordinates blockSimilitudes_iff_ambient scalarMatrixUnits
  scalarMatrixUnits_commute from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (B : BlockShape n)

private def ambientOfBlocks : B.Levi C.M →* C.H :=
  (matrixUnitCoordinates C).symm.toMonoidHom.comp (B.leviEmbedding C.M)

private theorem ambientOfBlocks_injective : Function.Injective (C.ambientOfBlocks B) :=
  (matrixUnitCoordinates C).symm.injective.comp (B.leviEmbedding_injective C.M)

private theorem ambientOfBlocks_apply (x : B.Levi C.M) (w : C.unitary.W)
    (i j : Fin n) :
    (C.ambientOfBlocks B x).val w i j = B.leviEmbedding C.M x i j w := rfl

private theorem matrixUnit_eq_ambientOfBlocks (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (x : C.standardLevi P) :
    C.matrixUnit x.val = C.ambientOfBlocks B (C.leviBlocks B P hP x) := by
  apply (matrixUnitCoordinates C).injective
  change C.linearMatrix x.val =
    matrixUnitCoordinates C ((matrixUnitCoordinates C).symm (B.leviEmbedding C.M
      (C.leviBlocks B P hP x)))
  rw [MulEquiv.apply_symm_apply, C.leviEmbedding_leviBlocks B P hP]

private theorem blockSimilitudes_of_ambientOfBlocks (hB : B.reverse = B)
    {g : C.G} {x : B.Levi C.M} (h : C.matrixUnit g = C.ambientOfBlocks B x) :
    (x, C.multiplier g) ∈ C.blockSimilitudes B hB :=
  (blockSimilitudes_iff_ambient C B hB _).mpr (h ▸ g.property)

private theorem exists_ambientOfBlocks_iff (h : C.H) :
    (∃ x : B.Levi C.M, C.ambientOfBlocks B x = h) ↔
      ∀ w : C.unitary.W, MulEquiv.piUnits h w ∈ B.leviSubgroup (C.unitary.B w) := by
  let e (i : Fin B.length) : GeneralLinear (B.size i) C.M ≃*
      ∀ w, GeneralLinear (B.size i) (C.unitary.B w) :=
    (matrixUnitCoordinates (C.antidiagonalRank (B.size i))).symm.trans MulEquiv.piUnits
  have he (x : B.Levi C.M) (w : C.unitary.W) :
      MulEquiv.piUnits (C.ambientOfBlocks B x) w =
        B.leviEmbedding (C.unitary.B w) (fun i => e i (x i) w) := by
    apply Units.ext
    apply Matrix.ext
    intro p q
    obtain ⟨⟨i, p⟩, rfl⟩ := B.indexEquiv.surjective p
    obtain ⟨⟨j, q⟩, rfl⟩ := B.indexEquiv.surjective q
    change (C.ambientOfBlocks B x).val w (B.index i p) (B.index j q) =
      B.leviEmbedding (C.unitary.B w) (fun i => e i (x i) w) (B.index i p) (B.index j q)
    rw [C.ambientOfBlocks_apply B]
    by_cases hij : i = j
    · subst j
      rw [B.leviEmbedding_apply_same, B.leviEmbedding_apply_same]
      rfl
    · rw [B.leviEmbedding_apply_ne C.M x p q hij,
        B.leviEmbedding_apply_ne (C.unitary.B w) _ p q hij]
      rfl
  constructor
  · rintro ⟨x, rfl⟩ w
    exact ⟨fun i => e i (x i) w, (he x w).symm⟩
  · intro hh
    choose y hy using hh
    let x : B.Levi C.M := fun i => (e i).symm (fun w => y w i)
    have hx (w : C.unitary.W) : (fun i => e i (x i) w) = y w := by
      funext i
      exact congrFun ((e i).apply_symm_apply (fun w => y w i)) w
    refine ⟨x, MulEquiv.piUnits.injective (funext fun w => ?_)⟩
    rw [he x w, hx w]
    exact hy w

end SimilitudeModel

private theorem map_leviEmbedding {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}
    (B : BlockShape n) (f : R →+* T) (x : B.Levi R) :
    Units.map f.mapMatrix.toMonoidHom (B.leviEmbedding R x) =
      B.leviEmbedding T (fun i => Units.map f.mapMatrix.toMonoidHom (x i)) := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  obtain ⟨⟨i, p⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, q⟩, rfl⟩ := B.indexEquiv.surjective q
  change f (B.leviEmbedding R x (B.index i p) (B.index j q)) =
    B.leviEmbedding T (fun i => Units.map f.mapMatrix.toMonoidHom (x i))
      (B.index i p) (B.index j q)
  by_cases hij : i = j
  · subst j
    rw [B.leviEmbedding_apply_same, B.leviEmbedding_apply_same]
    rfl
  · rw [B.leviEmbedding_apply_ne R x p q hij, B.leviEmbedding_apply_ne T _ p q hij, map_zero]

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (B : BlockShape n)

/-- Scalar extension on a linear block. -/
def linearBlockExtend (k : ℕ) : GeneralLinear k E.base.M →* GeneralLinear k E.upper.M :=
  Units.map E.coefficientExtend.mapMatrix.toMonoidHom

/-- The cyclic generator on a linear block. -/
def linearBlockAction (k : ℕ) : MulAut (GeneralLinear k E.upper.M) :=
  Units.mapEquiv E.coefficientAction.mapMatrix.toMulEquiv

private def linearBlockTupleAction : MulAut (B.Levi E.upper.M) :=
  MulEquiv.piCongrRight (fun i => E.linearBlockAction (B.size i))

private theorem ambientExtend_ambientOfBlocks (x : B.Levi E.base.M) :
    E.ambientExtend (E.base.ambientOfBlocks B x) =
      E.upper.ambientOfBlocks B (fun i => E.linearBlockExtend (B.size i) (x i)) := by
  apply (matrixUnitCoordinates E.upper).injective
  change Units.map E.coefficientExtend.mapMatrix.toMonoidHom
    (matrixUnitCoordinates E.base ((matrixUnitCoordinates E.base).symm (B.leviEmbedding E.base.M x))) =
    matrixUnitCoordinates E.upper ((matrixUnitCoordinates E.upper).symm
      (B.leviEmbedding E.upper.M (fun i => E.linearBlockExtend (B.size i) (x i))))
  simp only [MulEquiv.apply_symm_apply]
  exact map_leviEmbedding B E.coefficientExtend x

private theorem ambientAction_ambientOfBlocks (x : B.Levi E.upper.M) :
    E.ambientAction (E.upper.ambientOfBlocks B x) =
      E.upper.ambientOfBlocks B (E.linearBlockTupleAction B x) := by
  apply (matrixUnitCoordinates E.upper).injective
  change Units.map E.coefficientAction.toRingHom.mapMatrix.toMonoidHom
    (matrixUnitCoordinates E.upper ((matrixUnitCoordinates E.upper).symm (B.leviEmbedding E.upper.M x))) =
    matrixUnitCoordinates E.upper ((matrixUnitCoordinates E.upper).symm
      (B.leviEmbedding E.upper.M (E.linearBlockTupleAction B x)))
  simp only [MulEquiv.apply_symm_apply]
  exact map_leviEmbedding B E.coefficientAction.toRingHom x

private theorem orderedNorm_ambientOfBlocks (d : ℕ) (x : B.Levi E.upper.M) :
    orderedNorm E.ambientAction d (E.upper.ambientOfBlocks B x) =
      E.upper.ambientOfBlocks B (fun i => orderedNorm (E.linearBlockAction (B.size i)) d (x i)) := by
  rw [← orderedNorm_hom (E.upper.ambientOfBlocks B) (E.linearBlockTupleAction B) E.ambientAction
    (fun y => (E.ambientAction_ambientOfBlocks B y).symm) d x]
  congr 1
  funext i
  exact orderedNorm_hom (Pi.evalMonoidHom _ i) (E.linearBlockTupleAction B)
    (E.linearBlockAction (B.size i)) (fun _ => rfl) d x

private theorem matrixUnit_baseChange_leviBlocks (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (γ : E.base.standardLevi P) :
    E.upper.matrixUnit (E.baseChange γ.val) =
      E.upper.ambientOfBlocks B (fun i => E.linearBlockExtend (B.size i)
        (E.base.leviBlocks B P hP γ i)) := by
  change E.ambientExtend (E.base.matrixUnit γ.val) = _
  rw [E.base.matrixUnit_eq_ambientOfBlocks B P hP γ, E.ambientExtend_ambientOfBlocks B]

variable [NeZero n]

private theorem matrixUnit_norm_leviBlocks (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    E.upper.matrixUnit (E.norm δ.val) =
      E.upper.ambientOfBlocks B (fun i => orderedNorm (E.linearBlockAction (B.size i))
        E.degree (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i)) := by
  rw [E.norm_matrixUnit, E.upper.matrixUnit_eq_ambientOfBlocks B _ hPL δ,
    E.orderedNorm_ambientOfBlocks B]

/-- In the upper Levi, the cyclic generator acts blockwise on the linear
coordinates. -/
theorem leviBlocks_leviAction (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) (i : Fin B.length) :
    E.upper.leviBlocks B (E.upperLeviShape P) hPL (E.leviAction P δ) i =
      E.linearBlockAction (B.size i) (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i) := by
  have h : E.upper.leviBlocks B (E.upperLeviShape P) hPL (E.leviAction P δ) =
      E.linearBlockTupleAction B (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ) := by
    apply E.upper.ambientOfBlocks_injective B
    rw [← E.upper.matrixUnit_eq_ambientOfBlocks B _ hPL,
      ← E.ambientAction_ambientOfBlocks B, ← E.upper.matrixUnit_eq_ambientOfBlocks B _ hPL]
    rfl
  exact congrFun h i

/-- A Levi norm is the scalar norm on the common multiplier and ordinary
linear norm conjugacy on each of its blocks. -/
theorem isLeviNormOf_iff_linearBlocks (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (γ : E.base.standardLevi P) (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    E.IsLeviNormOf P γ δ ↔
      E.base.multiplier γ.val = E.scalarNorm (E.upper.multiplier δ.val) ∧
      ∀ i, ∃ t : GeneralLinear (B.size i) E.upper.M,
        MulAut.conj t (E.linearBlockExtend (B.size i) (E.base.leviBlocks B P hP γ i)) =
          orderedNorm (E.linearBlockAction (B.size i)) E.degree
            (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i) := by
  classical
  let xL : B.Levi E.upper.M := fun i =>
    E.linearBlockExtend (B.size i) (E.base.leviBlocks B P hP γ i)
  let ny : B.Levi E.upper.M := fun i => orderedNorm (E.linearBlockAction (B.size i)) E.degree
    (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i)
  have he (t : B.Levi E.upper.M) :
      MulAut.conj (E.upper.ambientOfBlocks B t) (E.upper.ambientOfBlocks B xL) =
        E.upper.ambientOfBlocks B ny ↔ ∀ i, MulAut.conj (t i) (xL i) = ny i := by
    simp only [MulAut.conj_apply, ← map_inv, ← map_mul,
      (E.upper.ambientOfBlocks_injective B).eq_iff]
    exact funext_iff
  unfold IsLeviNormOf
  rw [E.matrixUnit_baseChange_leviBlocks B P hP, E.matrixUnit_norm_leviBlocks B P hPL]
  apply and_congr_right'
  constructor
  · rintro ⟨g, hg, hgn⟩
    obtain ⟨t, rfl⟩ := (E.upper.exists_ambientOfBlocks_iff B g).mpr (by
      simpa only [hPL] using hg)
    exact fun i => ⟨t i, (he t).mp hgn i⟩
  · intro h
    choose t ht using h
    refine ⟨E.upper.ambientOfBlocks B t, ?_, (he t).mpr ht⟩
    simpa only [hPL] using
      (E.upper.exists_ambientOfBlocks_iff B (E.upper.ambientOfBlocks B t)).mp ⟨t, rfl⟩

/-- Leading and middle blocks suffice to test norm conjugacy. The same
multiplier determines the equations on the opposite blocks on both sides. -/
theorem isLeviNormOf_iff_retainedBlocks (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B)
    (γ : E.base.standardLevi P) (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    let xL : B.Levi E.upper.M := fun i => E.linearBlockExtend (B.size i)
      (E.base.leviBlocks B P hP γ i)
    let ny : B.Levi E.upper.M := fun i => orderedNorm (E.linearBlockAction (B.size i)) E.degree
      (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i)
    E.IsLeviNormOf P γ δ ↔
      E.base.multiplier γ.val = E.scalarNorm (E.upper.multiplier δ.val) ∧
      (∀ i : SimilitudeModel.LeadingBlock B, ∃ t : GeneralLinear (B.size i.val) E.upper.M,
        MulAut.conj t (xL i.val) = ny i.val) ∧
      (∀ i : SimilitudeModel.MiddleBlock B, ∃ t : GeneralLinear (B.size i.val) E.upper.M,
        MulAut.conj t (xL i.val) = ny i.val) := by
  dsimp only
  rw [E.isLeviNormOf_iff_linearBlocks B P hP hPL]
  let xL : B.Levi E.upper.M := fun i =>
    E.linearBlockExtend (B.size i) (E.base.leviBlocks B P hP γ i)
  let ny : B.Levi E.upper.M := fun i => orderedNorm (E.linearBlockAction (B.size i)) E.degree
    (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i)
  constructor
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i => h i.val, fun i => h i.val⟩
  · rintro ⟨hμ, hleft, hmid⟩
    refine ⟨hμ, fun i => ?_⟩
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · exact hleft ⟨i, hi⟩
    · exact hmid ⟨i, hi⟩
    · let μ := E.upper.multiplier (E.norm δ.val)
      have hμ' : E.upper.multiplier (E.baseChange γ.val) = μ := by
        change Units.map (algebraMap F E.extension.L).toMonoidHom (E.base.multiplier γ.val) =
          E.upper.multiplier (E.norm δ.val)
        rw [hμ, E.norm_multiplier]
      have hx : (xL, μ) ∈ E.upper.blockSimilitudes B hB := by
        rw [← hμ']
        exact E.upper.blockSimilitudes_of_ambientOfBlocks B hB
          (E.matrixUnit_baseChange_leviBlocks B P hP γ)
      have hy : (ny, μ) ∈ E.upper.blockSimilitudes B hB :=
        E.upper.blockSimilitudes_of_ambientOfBlocks B hB (E.matrixUnit_norm_leviBlocks B P hPL δ)
      have hrev : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
      obtain ⟨t, ht⟩ := hleft ⟨i.rev, hrev⟩
      change MulAut.conj t (xL i.rev) = ny i.rev at ht
      let T := E.upper.inverseAdjointOppositeBlock B hB i
      let s := scalarMatrixUnits E.upper (B.size i) μ
      have hxi : xL i = s * T (xL i.rev) :=
        (E.upper.mem_blockSimilitudes_iff B hB (xL, μ)).mp hx i
      have hyi : ny i = s * T (ny i.rev) :=
        (E.upper.mem_blockSimilitudes_iff B hB (ny, μ)).mp hy i
      refine ⟨T t, ?_⟩
      change MulAut.conj (T t) (xL i) = ny i
      rw [hxi, hyi, ← ht]
      simp only [MulAut.conj_apply]
      simp only [map_mul, map_inv, ← mul_assoc]
      exact congrArg (fun z => z * T (xL i.rev) * (T t)⁻¹)
        (scalarMatrixUnits_commute E.upper (B.size i) μ (T t)).eq.symm

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
