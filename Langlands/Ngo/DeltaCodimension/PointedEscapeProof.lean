import Langlands.Ngo.DeltaCodimension.LargeDegree
import Langlands.Ngo.DeltaCodimension.LargeDegreeProof
import Langlands.Ngo.DeltaCodimension.PointedEscape
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.AlgebraicGeometry.FlatCodimensionProof

/-! # Uniform codimension bounds on opens of the pointed Hitchin base -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry
open scoped ENat

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

/-- Flat pullback of the large-degree bounds at all defects up to a fixed index. -/
theorem pointedEscape : PointedEscapeStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ G _ p hchar ι _ M M' _ _ _ _ _ _ P _ i Θ _ _ ρ act hp
    B δ E H R _ _ s F hs hdeck hcoord b
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hchar' : GoodCharacteristic k (p.base.map i) := by
    unfold GoodCharacteristic
    rw [coxeterBound_map]
    exact hchar
  have : Flat B.cover.left := (toralTwistCover k P (p.base.map i) hchar' X.hom ρ act B).2.1
  choose N hN using largeDegree.{u,v,w,z} k X G p hchar i hp B E H R s F hs hdeck hcoord
  refine ⟨(Finset.range (b + 1)).sup N, ?_⟩
  intro D hD hdeg C T π rs A _ e σ hπ hσ U Δ x V
  let a := evaluation X e
  let q := V.ι ≫ forgetToRegular X rs a π x
  have : Flat π.left := inferInstanceAs (Flat (E.twistedCover D).left)
  have : Flat (pointedBase X rs a π x).hom :=
    MorphismProperty.of_isPullback (P := @Flat) (pointed_toral_isPullback X rs a π x) inferInstance
  have : Flat q := by
    unfold q forgetToRegular
    infer_instance
  let S := pointedAnisotropicDeltaStratum q (deltaAtPoint U.left Δ)
  have hall : ∀ d ≤ b, (d : ℕ∞) ≤ schemeCodim (S d) := by
    intro d hd
    have hle : N d ≤ (Finset.range (b + 1)).sup N :=
      Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
    have hbound := hN d D hD (lt_of_le_of_lt (Int.ofNat_le.mpr hle) hdeg) A e σ hπ hσ
    exact hbound.trans ((flatCodimension _ _ q).2 _ (S d) (Set.Subset.refl _))
  exact ⟨hall, fun d hd => lt_of_not_ge fun hdb => hd.not_ge (hall d hdb)⟩

end Langlands.Ngo.DeltaCodimension
