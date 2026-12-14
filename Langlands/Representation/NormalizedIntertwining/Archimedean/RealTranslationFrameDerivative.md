# Differentiating paired exterior tensor inclusions

`TranslationSplit.RealTranslationFrameDerivativeStatement` is the infinitesimal form of the coefficient inclusion used for Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7 (12), p. 630. If the three matrix exponential curves satisfy the block restriction identities at all real times, the paired inclusion intertwines the sum of the two infinitesimal actions with the ambient action.

`TranslationFrame.slope` identifies the differential of the finite module on the real matrix direction with the limit of the orbit difference quotient. The proof uses the smooth Harish-Chandra vectors and the exponential formula for the real general linear group. `derivative_scalar` applies this to a scalar diagonal direction, whose exponential acts trivially.

`realTranslationFrameDerivative` differentiates the group identity on pure tensors by applying the bilinear product rule for difference quotients to the inclusion. Uniqueness of the limit gives the identity, which extends to arbitrary vectors by tensor induction.
